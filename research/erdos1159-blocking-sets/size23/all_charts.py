"""Replay every normalized pencil independently, without a projective orbit reduction."""

import os
import subprocess
import tempfile
from collections import Counter
from itertools import combinations
from pathlib import Path


def passes_leading_product(columns):
    coefficients = [1]
    for x, multiplicity in enumerate(columns):
        for _ in range(multiplicity):
            shifted = [0] + [(x * c) % 13 for c in coefficients]
            coefficients.append(0)
            coefficients = [(a + b) % 13 for a, b in zip(coefficients, shifted)]
    return coefficients[10:13] == [0, 0, 0]


def profiles():
    for occupied in combinations(range(2, 13), 8):
        for count in (1, 2):
            for exceptional in combinations(occupied, count):
                yield tuple(
                    count if x in exceptional else 3 if x in occupied else 0
                    for x in range(13)
                )


def main():
    root = Path(__file__).resolve().parent
    charts = list(profiles())
    assert len(charts) == len(set(charts)) == 5940
    remaining = sorted(c for c in charts if passes_leading_product(c))
    assert len(remaining) == 90
    positive_controls = Counter()
    total_leaves = 0
    representatives = {}
    with tempfile.TemporaryDirectory() as scratch:
        binary = Path(scratch) / "replay23"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                str(root.parent / "pencil_replay.cpp"),
                "-o",
                str(binary),
            ],
            check=True,
        )
        for chart in remaining:
            label = "".join(map(str, chart))
            line = subprocess.check_output([str(binary), label], text=True).split()
            assert line[:2] == [label, "layers"] and line[6] == "blocking-by-cap"
            counts = tuple(map(int, line[2:6]))
            total_leaves += counts[-1]
            for entry in line[7:]:
                cap, number = map(int, entry.split("="))
                positive_controls[cap] += number
            if label in ("0000313303333", "0000323303323", "0000333031333"):
                representatives[label] = (counts, line[7:])
    assert representatives == {
        "0000313303333": ((1, 15, 4394, 181), ["8=7"]),
        "0000323303323": ((1, 15, 91260, 258), []),
        "0000333031333": ((1, 15, 2535, 27), []),
    }
    assert set(positive_controls) == {8}
    print(f"{len(charts)} input pencils, {len(remaining)} pass the leading product")
    print(f"{total_leaves} affine arrays tested across all 90 pencils")
    print(
        f"Blocking arrays by maximum line load: {dict(sorted(positive_controls.items()))}"
    )


if __name__ == "__main__":
    main()
