"""Classify size-24 controls using exhaustive projective frame image tests."""

from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "size23"))
from classify import LINES, PLANE, all_projectivities, normal, quadratic_representative


def signatures(points):
    """Line traces determine whether a point is essential and all frame invariants."""
    traces = [points & line for line in LINES]
    assert all(traces)
    return {p: tuple(sorted(len(t) for t in traces if p in t)) for p in points}


def classify24(witnesses):
    """Check all 46 (cap, affine_points) pairs, then print the three minimal examples."""
    core = quadratic_representative()
    core_sig = signatures(core)
    representatives = []
    minimal = []
    seen = set()
    kind = Counter()
    class_kind = Counter()
    for cap, affine in witnesses:
        points = frozenset({normal((x, y, 1)) for x, y in affine} | {(0, 1, 0)})
        assert len(points) == 24 and points not in seen
        seen.add(points)
        sig = signatures(points)
        assert max(max(s) for s in sig.values()) == cap
        assert any(s.count(1) >= 5 and max(s) <= 4 for s in sig.values())
        removable = [p for p in points if 1 not in sig[p]]
        if removable:
            assert len(removable) == 1
            sub = points - set(removable)
            sub_sig = signatures(sub)
            assert all(1 in s for s in sub_sig.values())
            assert all_projectivities(sub, core, sub_sig, core_sig)
        is_minimal = not removable
        kind[is_minimal, cap] += 1
        if any(all_projectivities(points, t, sig, ts) for t, ts in representatives):
            continue
        representatives.append((points, sig))
        class_kind[is_minimal, cap] += 1
        if is_minimal:
            order = len(all_projectivities(points, points, sig, sig))
            minimal.append(
                (cap, order, tuple(i for i, p in enumerate(PLANE) if p in points))
            )

    assert len(seen) == 46 and len(representatives) == 17
    assert kind == {(False, 8): 36, (False, 9): 7, (True, 8): 2, (True, 9): 1}
    assert class_kind == {(False, 8): 13, (False, 9): 1, (True, 8): 2, (True, 9): 1}
    assert sorted((cap, order) for cap, order, _ in minimal) == [(8, 1), (8, 2), (9, 1)]
    print(
        "46 size-24 arrays in 17 projective classes: 43 one-point extensions in 14 "
        "classes and three inclusion-minimal representatives in three classes."
    )
    print("Point IDs: (1,a,b) = 13*a+b; (0,1,b) = 169+b; (0,0,1) = 182.")
    for cap, order, ids in sorted(minimal):
        print("minimal cap", cap, "stabilizer", order, "point IDs", *ids)
    return minimal
