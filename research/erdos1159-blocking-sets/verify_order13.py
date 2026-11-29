"""Check witnesses and exhaust the odd prime-order symmetry classes in PG(2,13)."""

import argparse
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path


P = 13
POINTS = [(1, x, y) for x, y in product(range(P), repeat=2)]
POINTS += [(0, 1, x) for x in range(P)] + [(0, 0, 1)]


def normalize(v):
    inv = pow(next(x for x in v if x % P), -1, P)
    return tuple(x * inv % P for x in v)


def singer_power(v, exponent):
    x, y, z = v
    for _ in range(exponent):
        x, y, z = 2 * z % P, x, (y + z) % P
    return (x, y, z)


ACTIONS = {
    "3-singer": (3, lambda x, y, z: singer_power((x, y, z), 61)),
    "3-split": (3, lambda x, y, z: (x, 3 * y, 9 * z)),
    "3-homology": (3, lambda x, y, z: (x, y, 3 * z)),
    "7": (7, lambda x, y, z: (-y, x + 7 * y, z)),
    "13-elation": (13, lambda x, y, z: (x + y, y, z)),
    "13-regular": (13, lambda x, y, z: (x + y, y + z, z)),
    "61": (61, lambda x, y, z: singer_power((x, y, z), 3)),
}


def lines_of_plane():
    lines = [frozenset(p for p in POINTS if sum(x * y for x, y in zip(l, p)) % P == 0)
             for l in POINTS]
    assert len(set(lines)) == 183 and all(len(l) == 14 for l in lines)
    assert all(len(l & m) == 1 for l, m in combinations(lines, 2))
    return lines


def orbit_partition(action):
    order, transform = ACTIONS[action]
    unused = set(POINTS)
    orbits = []
    while unused:
        seed = min(unused)
        p = seed
        orbit = set()
        while p in unused:
            unused.remove(p)
            orbit.add(p)
            p = normalize(transform(*p))
        assert p == seed and len(orbit) in (1, order)
        orbits.append(orbit)
    assert max(map(len, orbits)) == order
    return orbits


def check_positive_examples(lines):
    witnesses = json.loads(Path(__file__).with_name("witnesses.json").read_text())
    counts = {"singer": [69, 48, 27, 21, 18], "split": [117, 9, 33, 18, 6],
              "homology": [70, 37, 28, 34, 14]}
    sizes = {"singer": 30, "split": 24, "homology": 31}
    for name, spectrum in counts.items():
        chosen = {tuple(p) for p in witnesses[name]}
        assert len(chosen) == len(witnesses[name]) == sizes[name] and chosen <= set(POINTS)
        transform = ACTIONS["3-" + name][1]
        assert {normalize(transform(*p)) for p in chosen} == chosen
        traces = [line & chosen for line in lines]
        histogram = Counter(map(len, traces))
        assert set(histogram) == set(range(1, 6))
        assert [histogram[j] for j in range(1, 6)] == spectrum
        tangent_points = set().union(*(t for t in traces if len(t) == 1))
        assert tangent_points == chosen
        print(f"{name}: {len(chosen)} points; line counts {spectrum}; every point has a tangent.")


def exclude_cap_four(action, lines):
    orbits = orbit_partition(action)
    # Lines with identical weight vectors impose exactly the same constraint.
    rows = sorted({tuple(len(line & orb) for orb in orbits) for line in lines})
    assert all(sum(row) == 14 for row in rows)
    covers = [sum(1 << i for i, w in enumerate(row) if w) for row in rows]
    overflow = [[sum(1 << i for i, w in enumerate(row) if load + w > 4)
                 for load in range(5)] for row in rows]
    nodes = 0

    def search(loads, candidates):
        nonlocal nodes
        nodes += 1
        for row, load in enumerate(loads):
            candidates &= ~overflow[row][load]
        missing = [cover & candidates for cover, load in zip(covers, loads) if load == 0]
        if not missing:
            return True
        # Every successful extension must select an orbit hitting this uncovered line.
        choices = min(missing, key=int.bit_count)
        while choices:
            first = choices & -choices
            choices ^= first
            candidates &= ~first
            i = first.bit_length() - 1
            if search([load + row[i] for load, row in zip(loads, rows)], candidates):
                return True
        return False

    found = search([0] * len(rows), (1 << len(orbits)) - 1)
    assert not found, f"Cap-four witness found for {action}"
    print(f"{action}: no invariant cap-four set ({nodes:,} search nodes).", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("actions", nargs="*", help="Optional subset of the seven group names")
    parser.add_argument("--witnesses-only", action="store_true")
    args = parser.parse_args()
    lines = lines_of_plane()
    check_positive_examples(lines)
    if not args.witnesses_only:
        for action in args.actions or ACTIONS:
            if action not in ACTIONS:
                parser.error(f"Unknown action {action}. Choose from {', '.join(ACTIONS)}.")
            exclude_cap_four(action, lines)
