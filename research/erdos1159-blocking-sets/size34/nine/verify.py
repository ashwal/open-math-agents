"""Rebuild the nine-bisecant exclusions and check every geometrical skip and orbit mass."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import combinations
from math import comb
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from high_concurrence import arrangements
from grid_referee import search
from plane import pts, ix, cross, norm

SOURCE = Path(__file__).resolve().parent
CENSUS = "938660bf324f83b5a9ccff666ab1be24658627303a2ede60fa14277e208aacf2"
TRANSCRIPT = "c526a8808dd62018676494f0f76c76d9229152feae997a4ff766876dcf793ed9"


def high_concurrence():
    for height, expected in [(4, (6427, 8092, 18978)), (5, (998, 10787, 1078))]:
        total = multiplicity = nodes = 0
        for affine, ideal, bisecants, orbit_size in arrangements(height):
            feasible, cost = search(affine, ideal, bisecants)
            if feasible:
                raise RuntimeError(
                    f"The relaxed high-concurrence model admitted {bisecants}"
                )
            total += 1
            multiplicity += orbit_size
            nodes += cost
        assert (total, multiplicity, nodes) == expected
        print(
            f"Concurrence {height}: excluded {total} arrangements in {nodes} nodes.",
            flush=True,
        )


def audit_search(sets, reports):
    data = sets.read_bytes()
    assert sha256(data).hexdigest() == CENSUS
    inputs = data.splitlines()
    assert len(inputs) == 405923
    rows = {}
    for path in reports:
        for line in path.read_bytes().splitlines():
            i, t, status, nodes = map(int, line.split())
            if i in rows:
                raise RuntimeError(f"Duplicate case {i}")
            rows[i] = (t, status, nodes)
    assert len(rows) == len(inputs)
    join = [[None] * 183 for _ in pts]
    for i, j in combinations(range(183), 2):
        join[i][j] = join[j][i] = ix[norm(cross(pts[i], pts[j]))]
    digest = sha256()
    counts = Counter()
    total_nodes = 0
    for i, line in enumerate(inputs):
        t, *base = map(int, line.split())
        assert len(set(base)) == len(base) == 9
        multiplicities = Counter(join[a][b] for a, b in combinations(base, 2))
        assert set(multiplicities.values()) <= {1, 3}
        assert sum(x == 3 for x in multiplicities.values()) == t
        if t > 6:
            expected = -2
        elif any(8 - len({join[a][b] for b in base if a != b}) > 2 for a in base):
            expected = -3
        else:
            expected = 0
        triple_count, status, nodes = rows[i]
        if t != triple_count or status != expected or ((nodes > 0) != (status == 0)):
            raise RuntimeError(f"Unverified census case {i}: {rows[i]}")
        digest.update(f"{i} {t} {status} {nodes}\n".encode())
        counts[status] += 1
        total_nodes += nodes
    assert counts == {0: 199378, -2: 12424, -3: 194121}
    assert total_nodes == 13658509 and digest.hexdigest() == TRANSCRIPT
    print(
        f"Verified all {len(rows)} census cases in {total_nodes} search nodes. SHA-256 {TRANSCRIPT}",
        flush=True,
    )


def census(build, jobs, limit):
    for name in ("census", "orbit_mass", "batch"):
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                SOURCE / (name + ".cpp"),
                "-o",
                build / name,
            ],
            check=True,
        )
    group_order = 183 * 182 * 169 * 144
    extension_count = group_order // 24 * 179 + 183 * comb(14, 3) * 169 * 168
    representatives = build / "orbits.txt"
    for size, expected_classes in [(5, 7), (6, 88), (7, 1429), (8, 25851), (9, 405923)]:
        with representatives.open("wb") as stream:
            subprocess.run([build / "census", str(size)], stdout=stream, check=True)
        with representatives.open("rb") as stream:
            result = subprocess.check_output(
                [build / "orbit_mass", str(size)], stdin=stream
            )
        seen_size, classes, mass, extensions = map(int, result.split())
        assert (seen_size, classes) == (size, expected_classes)
        assert extension_count == size * mass
        extension_count = extensions
        print(
            f"Size {size}: {classes} distinct orbits, {mass} labeled subsets.",
            flush=True,
        )
    assert mass == 327341236145924

    def shard(i):
        path = build / f"shard{i}.log"
        with representatives.open("rb") as stream, path.open("wb") as out:
            subprocess.run(
                [build / "batch", str(i), str(jobs), str(limit)],
                stdin=stream,
                stdout=out,
                check=True,
            )
        return path

    with ThreadPoolExecutor(jobs) as pool:
        reports = list(pool.map(shard, range(jobs)))
    audit_search(representatives, reports)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--part", choices=("all", "census", "high"), default="all")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument(
        "--limit", type=int, default=120, help="Seconds per native instance"
    )
    args = parser.parse_args()
    if args.jobs < 1 or args.limit < 1 or not __debug__:
        raise SystemExit("Enable assertions and use positive job and timeout limits.")
    if args.part != "census":
        high_concurrence()
    if args.part != "high":
        with TemporaryDirectory(prefix="nine-bisecants-") as scratch:
            census(Path(scratch), args.jobs, args.limit)


if __name__ == "__main__":
    main()
