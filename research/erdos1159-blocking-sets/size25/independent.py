"""Independently construct all marginal pairs and exhaust them with a full constraint scan."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

SOURCE = Path(__file__).resolve().parent


def solve(binary, instances):
    result = subprocess.run(
        [binary], input=b"".join(instances), capture_output=True, check=True
    )
    rows = [line.split() for line in result.stdout.splitlines()]
    if len(rows) != len(instances) or any(
        len(row) != 2 or row[0] != b"UNSAT" for row in rows
    ):
        raise RuntimeError(
            f"Unexpected search result for marginals starting at {instances[0]!r}"
        )
    return [int(row[1]) for row in rows]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    if args.jobs < 1:
        raise SystemExit("The number of workers must be positive.")
    with TemporaryDirectory(prefix="independent-size25-") as scratch:
        work = Path(scratch)
        cxx = os.environ.get("CXX", "c++")
        for name in ("check_margins", "independent"):
            subprocess.run(
                [cxx, "-O3", "-std=c++17", SOURCE / (name + ".cpp"), "-o", work / name],
                check=True,
            )
        subprocess.run([work / "check_margins"], cwd=work, check=True)
        cases = (work / "pairs_independent.txt").read_bytes().splitlines(keepends=True)
        if len(cases) != 4441 or len(set(cases)) != len(cases):
            raise RuntimeError("Expected 4,441 unique pairs")
        batches = [cases[i : i + 32] for i in range(0, len(cases), 32)]
        with ThreadPoolExecutor(args.jobs) as pool:
            totals = list(
                pool.map(lambda batch: solve(work / "independent", batch), batches)
            )
        nodes = [count for group in totals for count in group]
        for secant, lo, hi in [(2, 0, 45), (3, 45, 255), (4, 255, 4441)]:
            if not all(
                25 - sum(map(int, case.split()[:13])) == secant for case in cases[lo:hi]
            ):
                raise RuntimeError("Unexpected secant class")
            print(
                f"Secant {secant}: excluded {hi-lo} marginal pairs in {sum(nodes[lo:hi])} nodes."
            )
        print("All 4,441 independent cases excluded.")


if __name__ == "__main__":
    main()
