"""Independently check coverage of the fixed-frame hexads and distinguished-point placements."""

from collections import Counter, defaultdict
from itertools import combinations, permutations
from pathlib import Path
import json
import sys

from geometry import PLANE

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "size23"))
from classify import adjugate, apply, cross, frame_matrix, normal

index = {p: i for i, p in enumerate(PLANE)}
frame = tuple(sorted(index[p] for p in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]))
joining = {
    tuple(sorted((i, j))): normal(cross(PLANE[i], PLANE[j]))
    for i, j in combinations(range(183), 2)
}


def multiple(hexad):
    dual_lines = defaultdict(set)
    for a, b in combinations(hexad, 2):
        dual_lines[joining[a, b]].update((a, b))
    if any(len(marks) >= 4 for marks in dual_lines.values()):
        return None
    triples = [tuple(sorted(marks)) for marks in dual_lines.values() if len(marks) == 3]
    if any(set(t) & set(u) for t, u in combinations(triples, 2)):
        return None
    return tuple(sorted(triples))


def placements(points):
    if not points:
        yield ()
        return
    first, *rest = points
    for small in placements(rest):
        yield ((first,),) + small
    for j, other in enumerate(rest):
        for small in placements(rest[:j] + rest[j + 1 :]):
            yield ((first, other),) + small


def normalized_frames(hexad):
    for four in permutations(hexad, 4):
        matrix = frame_matrix([PLANE[i] for i in four])
        if matrix is None:
            continue
        inv = adjugate(matrix)
        yield tuple(index[normal(apply(inv, PLANE[i]))] for i in hexad)


def sort_groups(groups):
    return tuple(sorted(tuple(sorted(g)) for g in groups))


def main():
    jobs = json.loads(Path("jobs.json").read_text())
    left = {}
    histogram = Counter()
    for extras in combinations(sorted(set(range(183)) - set(frame)), 2):
        points = tuple(sorted(frame + extras))
        triple = multiple(points)
        if triple is not None:
            left[points] = triple
            histogram[len(triple)] += 1
    assert histogram == {0: 4015, 1: 7920, 2: 363}
    by_hexad = defaultdict(list)
    for _, base, pattern, flags, weight in jobs:
        by_hexad[tuple(base)].append((sort_groups(pattern), flags, weight))
    orbit_hist = Counter()
    total_placements = 0
    for base, rows in by_hexad.items():
        triple = left[base]
        normalized = set(normalized_frames(base))
        orbit = {tuple(sorted(image)) for image in normalized}
        assert orbit <= left.keys()
        for image in orbit:
            del left[image]
        orbit_hist[len(triple)] += 1
        free = sorted(set(base) - {i for g in triple for i in g})
        patterns = {sort_groups(triple + part) for part in placements(free)}
        total_placements += len(patterns)
        automorphisms = [
            dict(zip(base, perm)) for perm in normalized if tuple(sorted(perm)) == base
        ]
        assert automorphisms
        for part, flags, weight in rows:
            expected = {index[joining[g[0], g[1]]] for g in part if len(g) > 1}
            assert expected == set(flags)
            equiv = {
                sort_groups([[perm[i] for i in g] for g in part])
                for perm in automorphisms
            }
            assert equiv <= patterns and len(equiv) == weight
            patterns -= equiv
        assert not patterns
    assert not left and orbit_hist == {0: 26, 1: 31, 2: 6}
    assert len(by_hexad) == 63 and total_placements == 2106 and len(jobs) == 1107
    print(dict(sorted(histogram.items())), dict(sorted(orbit_hist.items())))
    print(
        "63 base line arrangements and all 2106 distinguished-point placements, in 1107 cases."
    )


if __name__ == "__main__":
    main()
