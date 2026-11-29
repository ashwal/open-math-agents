"""Verify the overlap bound for projective copies of the Illés–Pisinger blocker."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    witness = json.loads((here / "witnesses.json").read_text())["split"]
    data = "".join(" ".join(map(str, p)) + "\n" for p in witness)
    with TemporaryDirectory(prefix="blocking13-overlap-") as scratch:
        exe = Path(scratch) / "search"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O3",
                        str(here / "overlap.cpp"), "-o", str(exe)], check=True)
        subprocess.run([str(exe)], input=data, text=True, check=True)
