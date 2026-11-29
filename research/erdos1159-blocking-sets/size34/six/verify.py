"""Rebuild and verify the 1,107 six-bisecant cases in a temporary directory."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

SOURCE = Path(__file__).resolve().parent
TRANSCRIPT = "9b5e497c9d6903ae9e4de4178bdd001939346826464df23f77a1f67c65bc1092"
CNF_DIGEST = "5b2c05d99c6c4e1fcbe012855e9418ec382e478d7921fd0fdeb2e1c794a473eb"


def native_case(binary, entry):
    index, (arrangement, lines, _, fixed, orbit_size) = entry
    run = subprocess.run(
        [binary, "3600", *map(str, lines), *map(str, fixed)],
        check=True,
        text=True,
        capture_output=True,
    )
    result = re.fullmatch(r"result 0 nodes (\d+) time [0-9.]+\n", run.stdout)
    if result is None:
        raise RuntimeError(f"Search did not exclude case {index}: {run.stdout}")
    return index, arrangement, orbit_size, int(result.group(1))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument(
        "--lrat",
        nargs=2,
        metavar=("CADICAL", "LRAT_CHECK"),
        help="make and independently check an ASCII LRAT proof for each case",
    )
    parser.add_argument(
        "--limit", type=int, default=120, help="CaDiCaL seconds per case"
    )
    parser.add_argument(
        "--check-cnf", action="store_true", help="recompute the ordered CNF digest"
    )
    args = parser.parse_args()
    if args.jobs < 1 or args.limit < 1 or not __debug__:
        raise SystemExit(
            "Enable assertions and provide positive job and timeout limits."
        )
    with TemporaryDirectory(prefix="six-bisecants-") as scratch:
        build = Path(scratch)
        for script in ("arrangements.py", "jobs.py", "coverage.py"):
            subprocess.run([sys.executable, SOURCE / script], cwd=build, check=True)
        jobs = json.loads((build / "jobs.json").read_text())
        binary = build / "six"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-O3",
                "-std=c++17",
                SOURCE / "six.cpp",
                "-o",
                binary,
            ],
            cwd=build,
            check=True,
        )
        with ThreadPoolExecutor(args.jobs) as pool:
            rows = list(
                pool.map(lambda entry: native_case(binary, entry), enumerate(jobs))
            )
        checksum = sha256(json.dumps(rows, separators=(",", ":")).encode()).hexdigest()
        if (
            len(rows) != 1107
            or sum(row[3] for row in rows) != 1_685_326
            or checksum != TRANSCRIPT
        ):
            raise RuntimeError("Native search transcript mismatch")
        print(
            f"Verified {len(rows)} native cases in 1,685,326 nodes. SHA-256 {checksum}",
            flush=True,
        )
        if args.check_cnf:
            from cardinality import encode

            digest = sha256()
            for job in jobs:
                individual = sha256(encode(job).text().encode()).hexdigest()
                digest.update((individual + "\n").encode())
            if digest.hexdigest() != CNF_DIGEST:
                raise RuntimeError(
                    "Cardinality instances differ from the checked proof corpus"
                )
            print(
                f"Verified {len(jobs)} encoded instances. SHA-256 {CNF_DIGEST}",
                flush=True,
            )
        if args.lrat:
            from shutil import which

            binaries = [which(name) for name in args.lrat]
            if not all(binaries):
                raise SystemExit(
                    "Both proof-generation and proof-checking executables must be available."
                )
            binaries = [str(Path(name).resolve()) for name in binaries]
            subprocess.run(
                [
                    sys.executable,
                    SOURCE / "verify_lrat.py",
                    *binaries,
                    "--jobs",
                    str(args.jobs),
                    "--limit",
                    str(args.limit),
                ],
                cwd=build,
                check=True,
            )


if __name__ == "__main__":
    main()
