"""Find every projective stabilizer element and test every one-point extension at size 46."""

import ast
from collections import Counter
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "size23"))
from classify import LINES, PLANE, all_projectivities


def points_from_certificate():
    source = (ROOT / "LocalCapFive.lean").read_text()
    points = []
    for name in ("base", "additions"):
        match = re.search(r"def " + name + r" : List Triple :=\s*(\[[^\]]*\])", source)
        if match is None:
            raise RuntimeError(f"Missing {name} in coordinate certificate")
        points.extend(ast.literal_eval(match[1]))
    if len(set(points)) != len(points) or not set(points) <= set(PLANE):
        raise RuntimeError("Duplicate or unnormalized endpoint coordinates")
    return set(points)


def main():
    points = points_from_certificate()
    loads = [len(line & points) for line in LINES]
    spectrum = Counter(loads)
    if len(points) != 46 or spectrum != {1: 34, 2: 24, 3: 13, 4: 37, 5: 75}:
        raise RuntimeError(f"Unexpected line loads: {spectrum}")
    signatures = {p: tuple(sorted(n for line, n in zip(LINES, loads) if p in line)) for p in points}
    maps = all_projectivities(points, points, signatures, signatures)
    if len(maps) != 3:
        raise RuntimeError(f"Found {len(maps)} stabilizer elements")
    saturated = set().union(*(line for line, load in zip(LINES, loads) if load == 5))
    extensions = set(PLANE) - points - saturated
    if extensions:
        raise RuntimeError(f"Found admissible extensions: {extensions}")
    print(f"Verified {len(points)} points, all {len(loads)} line loads, order-three full stabilizer, "
          "and no one-point extension.")


if __name__ == "__main__":
    main()
