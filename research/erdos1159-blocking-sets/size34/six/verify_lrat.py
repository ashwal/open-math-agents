"""Independently check the UNSAT proof for each six-secant template, deleting it after verification."""

from cardinality import encode
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import subprocess


EXPECTED = "5b2c05d99c6c4e1fcbe012855e9418ec382e478d7921fd0fdeb2e1c794a473eb"


def run_job(args):
    i, job, solver, checker, seconds = args
    return check_dimacs(i, encode(job).text().encode(), solver, checker, seconds)


def check_dimacs(i, data, solver, checker, seconds):
    """Generate a proof for DIMACS bytes, then give those same bytes to the checker."""
    with TemporaryDirectory() as scratch:
        cnf = Path(scratch) / "instance.cnf"
        proof = Path(scratch) / "instance.lrat"
        cnf.write_bytes(data)
        done = subprocess.run(
            [
                solver,
                "-q",
                "--lrat",
                "--no-binary",
                "-t",
                str(seconds),
                str(cnf),
                str(proof),
            ],
            text=True,
            capture_output=True,
        )
        if done.returncode == 0:
            return i, "UNKNOWN", sha256(data).hexdigest(), 0
        if done.returncode != 20 or "s UNSATISFIABLE" not in done.stdout:
            raise RuntimeError(
                (i, done.returncode, done.stdout[-300:], done.stderr[-300:])
            )
        checked = subprocess.run(
            [checker, str(cnf), str(proof)], capture_output=True, text=True
        )
        if checked.returncode or "c VERIFIED" not in checked.stdout.splitlines():
            raise RuntimeError(
                (i, checked.returncode, checked.stdout[-500:], checked.stderr[-300:])
            )
        return i, "VERIFIED", sha256(data).hexdigest(), proof.stat().st_size


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("solver")
    ap.add_argument("checker")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--limit", type=int, default=45)
    ap.add_argument("--cases", type=int, nargs="*")
    args = ap.parse_args()
    jobs = json.loads(Path("jobs.json").read_text())
    cases = range(len(jobs)) if args.cases is None else args.cases
    task = ((i, jobs[i], args.solver, args.checker, args.limit) for i in cases)
    with ProcessPoolExecutor(args.jobs) as pool:
        hashes = []
        for i, status, digest, proof_size in pool.map(run_job, task):
            print(i, status, digest, proof_size, flush=True)
            if status != "VERIFIED":
                raise SystemExit(f"Case {i} exceeded the time limit")
            hashes.append(digest)
        combined = sha256("".join(h + "\n" for h in hashes).encode()).hexdigest()
        if args.cases is None and (len(hashes) != 1107 or combined != EXPECTED):
            raise SystemExit("Complete CNF manifest mismatch")
        print(f"Verified {len(hashes)} LRAT proofs. Ordered CNF digest {combined}.")
