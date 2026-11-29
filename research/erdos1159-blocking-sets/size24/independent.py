"""Independently enumerate the pencil classes and all compatible 24-point arrays."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import os
import subprocess
import tempfile


def projectivities():
    # Field operations on F_13 union {infinity}, with infinity encoded as 13.
    translation = tuple((x + 1) % 13 for x in range(13)) + (13,)
    dilation = tuple(2 * x % 13 for x in range(13)) + (13,)
    inversion = (13,) + tuple(pow(x, -1, 13) for x in range(1, 13)) + (0,)
    identity = tuple(range(14))
    group = {identity}
    pending = [identity]
    while pending:
        previous = pending.pop()
        for transform in (translation, dilation, inversion):
            product = tuple(transform[previous[x]] for x in range(14))
            if product not in group:
                pending.append(product)
                group.add(product)
    assert len(group) == 2184
    return group


def pencil_classes():
    group = projectivities()
    for occupied_count, initial_count, passing_count, class_count in (
        (8, 1320, 80, 2),
        (9, 22770, 330, 8),
    ):
        candidates = 0
        selected = set()
        for occupied in combinations(range(2, 13), occupied_count):
            # Starting with three ordinates per occupied column, spend the deficit
            # in steps of one (a double column) or two (a single column).
            deficit = 3 * occupied_count - 23
            for singles in range(deficit // 2 + 1):
                doubles = deficit - 2 * singles
                for one in combinations(occupied, singles):
                    for two in combinations(sorted(set(occupied) - set(one)), doubles):
                        candidates += 1
                        chart = tuple(
                            1
                            if x in one
                            else 2
                            if x in two
                            else 3
                            if x in occupied
                            else 0
                            for x in range(14)
                        )
                        coefficients = [1]
                        for x in occupied:
                            for _ in range(chart[x]):
                                shifted = [0] + [x * c for c in coefficients]
                                coefficients.append(0)
                                coefficients = [
                                    (a + b) % 13 for a, b in zip(coefficients, shifted)
                                ]
                        if coefficients[11:13] == [0, 0]:
                            selected.add(chart)
        assert candidates == initial_count and len(selected) == passing_count
        classes = 0
        while selected:
            first = min(selected)
            full_orbit = {tuple(first[i] for i in permutation) for permutation in group}
            covered = {c for c in full_orbit if c[0] == c[1] == c[13] == 0}
            assert covered <= selected
            selected.difference_update(covered)
            classes += 1
            yield "".join(map(str, first[:13])), len(covered)
        assert classes == class_count


def main():
    root = Path(__file__).resolve().parent
    total = 0
    blocking = Counter()
    with tempfile.TemporaryDirectory() as scratch:
        binary = Path(scratch) / "replay"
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
        for label, represented in pencil_classes():
            row = subprocess.check_output([str(binary), label], text=True).split()
            assert row[0:2] == [label, "layers"] and row[6] == "blocking-by-cap"
            leaves = int(row[5])
            total += leaves
            local = {}
            for entry in row[7:]:
                cap, count = map(int, entry.split("="))
                local[cap] = count
                blocking[cap] += count
            print(label, represented, leaves, local, flush=True)
    assert total == 14883 and dict(blocking) == {8: 38, 9: 8}
    print(
        "Complete arrays:",
        total,
        "blocking arrays by cap:",
        dict(sorted(blocking.items())),
    )


if __name__ == "__main__":
    main()
