"""Check an independent primal-incidence encoding on 42 recorded nine-bisecant cases."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import shutil
import sys

SOURCE = Path(__file__).resolve().parent
sys.path.insert(0, str(SOURCE.parent / "six"))
from cardinality import CNF
from geometry import LINES
from verify_lrat import check_dimacs

pencils = [tuple(i for i, line in enumerate(LINES) if p in line) for p in range(183)]


def encode(bisecants):
    B = set(bisecants)
    assert len(B) == 9
    f = CNF()
    selected = [f.var() for _ in LINES]
    tri = {i: f.var() for i in range(183) if i not in B}
    f.exact(34, selected)
    f.exact(16, list(tri.values()))
    for l, points in enumerate(LINES):
        values = [selected[p] for p in points]
        if l in B:
            f.exact(2, values)
            continue
        thresholds = f.thresholds(values, 5)
        f.clause(thresholds[1])
        f.clause(-thresholds[5])
        f.clause(-thresholds[2], thresholds[3])
        f.clause(-tri[l], thresholds[3])
        f.clause(-tri[l], -thresholds[4])
        f.clause(tri[l], -thresholds[3], thresholds[4])
    weight = {}
    moment = []
    for p, lines in enumerate(pencils):
        a = sum(l in B for l in lines)
        choices = [tri[l] for l in lines if l in tri]
        g = f.thresholds(choices)
        types = {}
        for b in range(len(choices) + 1):
            members = []
            for marked in (0, 1):
                # Sum of line loads through P is k+q*marked. This uniquely
                # determines the required integer number of four-secants at P.
                remaining = 34 + 13 * marked - 14 - a - 2 * b
                if remaining % 3 == 0 and 0 <= remaining // 3 <= 14 - a - b:
                    v = (b + 2 * a + marked - 1) // 3
                    if (not a or 1 <= v <= 3) and 0 <= v * (v - 1) // 2 <= 12:
                        members.append(marked)
                        types[b] = v
            assert len(members) <= 1
            if not members:
                f.clause(-g[b], g[b + 1])
            else:
                f.clause(-g[b], g[b + 1], selected[p] if members[0] else -selected[p])
        if not types:
            f.clause()
            continue
        assert list(types.values()) == sorted(types.values())

        def lower(x):
            return next((g[k] for k, v in types.items() if v >= x), f.false)

        for x in range(2, max(types.values()) + 1):
            moment.extend([lower(x)] * (x - 1))
        if a:
            weight[p] = [lower(2), lower(3)]
    for l in B:
        f.exact(2, [v for p in LINES[l] for v in weight[p]])
    f.exact(12, moment)
    return f


def run_sample(args):
    label, index, lines, solver, checker, seconds = args
    key = (label, index)
    return check_dimacs(key, encode(lines).text().encode(), solver, checker, seconds)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cadical")
    parser.add_argument("lrat_check")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--limit", type=int, default=120)
    args = parser.parse_args()
    if args.jobs < 1 or args.limit < 1 or not __debug__:
        raise SystemExit("Enable assertions and use positive job and timeout limits.")
    binaries = [shutil.which(n) for n in [args.cadical, args.lrat_check]]
    if not all(binaries):
        raise SystemExit(
            "Expected both CaDiCaL and lrat-check on the path or at supplied paths."
        )
    rows = json.loads((SOURCE / "samples.json").read_text())
    assert len(rows) == 42 and len({tuple(sorted(p)) for _, _, p in rows}) == 42
    tasks = [(*row, *binaries, args.limit) for row in rows]
    overall = sha256()
    with ProcessPoolExecutor(args.jobs) as pool:
        for key, status, digest, size in pool.map(run_sample, tasks):
            print(*key, status, digest, size, flush=True)
            if status != "VERIFIED":
                raise SystemExit(f"Unverified sample {key}")
            overall.update((digest + "\n").encode())
    print(
        f"Verified all {len(rows)} sampled LRAT proofs. Ordered CNF digest {overall.hexdigest()}."
    )


if __name__ == "__main__":
    main()
