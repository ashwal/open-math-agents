"""Replay the size-34 finite-field exclusion on the symmetry classes or all 792 pencils."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import combinations, permutations
import json
import os
from pathlib import Path
import subprocess
import tempfile


EXPECTED = {
    (False, 6): (
        83,
        57867351,
        "4304dc11ba2f103b2590dbcb4a11cafd4c109980299ac66aba97fb2d3b454c70",
    ),
    (False, 7): (
        62,
        14145435,
        "5e43af523b2d2d73b1ac99084eb2eec68d0d5a0903c0176fa09f69dec5808261",
    ),
    (True, 6): (
        462,
        315330075,
        "c57585c3840271315b6759906b6fc5a25b41aed22ae1f9154935fbab7d23c84f",
    ),
    (True, 7): (
        330,
        73883188,
        "cb92a6509ee2892c80841ed76edd6321693ad57d391a00fd0c9dec3891e064a4",
    ),
}


def orbit(pencil):
    def transform(u, permutation):
        coord = (u, -u - 1, 1)
        return coord[permutation[0]] * pow(coord[permutation[2]], -1, 13) % 13

    return {
        tuple(sorted(transform(u, perm) for u in pencil))
        for perm in permutations(range(3))
    }


def partitions(size, raw):
    pencils = set(combinations(range(1, 12), size))
    total_size = len(pencils)
    covered = 0
    while pencils:
        representative = min(pencils)
        equivalents = {representative} if raw else orbit(representative)
        assert equivalents <= pencils
        pencils.difference_update(equivalents)
        covered += len(equivalents)
        yield representative, len(equivalents)
    assert covered == total_size


def check(binary, job):
    pencil, multiplicity = job
    output = subprocess.check_output(
        [str(binary), "0", *map(str, pencil)], text=True
    ).split()
    assert len(output) == 2 and output[0] == "UNSAT" and int(output[1]) > 0, (
        pencil,
        output,
    )
    return pencil, multiplicity, int(output[1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--raw", action="store_true", help="search every distinguished pencil"
    )
    parser.add_argument("--jobs", type=int, default=2, help="simultaneous searches")
    args = parser.parse_args()
    if not __debug__ or args.jobs < 1:
        raise SystemExit("Enable assertions and select a positive job count.")
    root = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as scratch:
        binary = Path(scratch) / "coordinate-search"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-O3",
                "-std=c++17",
                str(root / "referee.cpp"),
                "-o",
                str(binary),
            ],
            check=True,
        )
        with ThreadPoolExecutor(args.jobs) as workers:
            for size in (7, 6):
                jobs = partitions(size, args.raw)
                rows = list(workers.map(lambda job: check(binary, job), jobs))
                serialized = json.dumps(sorted(rows), separators=(",", ":")).encode()
                result = (
                    len(rows),
                    sum(row[2] for row in rows),
                    sha256(serialized).hexdigest(),
                )
                assert result == EXPECTED[args.raw, size], result
                print(size, *result, flush=True)


if __name__ == "__main__":
    main()
