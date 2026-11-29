"""Classify the normalized 23-point blockers returned by verify.run (Python 3.10+).

A projectivity is uniquely determined by the ordered image of a projective frame:
four points with no collinear triple. Select one such source frame, enumerate every
possible target frame with the same four pointwise line-load signatures, and test
the resulting projectivity against all 23 points. These signatures are incidence
invariants, so skipping other target frames cannot discard a projectivity.
"""

from collections import Counter
from itertools import combinations, product

Q = 13


def normal(v):
    first = next(i % Q for i in v if i % Q)
    return tuple(i * pow(first, -1, Q) % Q for i in v)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b)) % Q


def cross(a, b):
    return tuple(
        (a[(i + 1) % 3] * b[(i + 2) % 3] - a[(i + 2) % 3] * b[(i + 1) % 3]) % Q
        for i in range(3)
    )


def apply(m, v):
    return tuple(dot(r, v) for r in m)


def multiply(a, b):
    return tuple(tuple(dot(r, c) for c in zip(*b)) for r in a)


def adjugate(m):
    a, b, c = zip(*m)
    return (cross(b, c), cross(c, a), cross(a, b))


def frame_matrix(frame):
    """Maps the three coordinate points and (1,1,1) onto frame, in order."""
    a, b, c, d = frame
    if dot(cross(a, b), c) == 0:
        return None
    m = tuple(zip(a, b, c))
    scales = apply(adjugate(m), d)
    if 0 in scales:
        return None
    return tuple(tuple(v * s % Q for v, s in zip(row, scales)) for row in m)


PLANE = (
    [(1, x, y) for x, y in product(range(Q), repeat=2)]
    + [(0, 1, x) for x in range(Q)]
    + [(0, 0, 1)]
)
LINES = [{p for p in PLANE if dot(line, p) == 0} for line in PLANE]


def point_signatures(points):
    loads = [len(points & line) for line in LINES]
    assert Counter(loads) == {1: 104, 2: 51, 3: 6, 4: 19, 7: 2, 8: 1}
    signatures = {
        p: tuple(sorted(n for n, l in zip(loads, LINES) if p in l)) for p in points
    }
    assert all(
        1 in sig for sig in signatures.values()
    )  # private tangent at every point
    assert any(sig.count(1) == 6 and max(sig) <= 4 for sig in signatures.values())
    return signatures


def all_projectivities(source, target, src_sig, dst_sig):
    frequencies = Counter(src_sig.values())
    if frequencies != Counter(dst_sig.values()):
        return []
    order = sorted(source, key=lambda p: (frequencies[src_sig[p]], p))
    frame = next(f for f in combinations(order, 4) if frame_matrix(f) is not None)
    undo_frame = adjugate(frame_matrix(frame))
    domains = [[p for p in sorted(target) if dst_sig[p] == src_sig[v]] for v in frame]
    answers = []
    for image in product(*domains):
        m = frame_matrix(image)
        if m is None:
            continue
        transform = multiply(m, undo_frame)
        if {normal(apply(transform, p)) for p in source} == target:
            answers.append(transform)
    return answers


def classify(witnesses):
    """Assert one class, essentiality, spectrum and full stabilizer order. Return maps."""
    witnesses = list(witnesses)
    assert len(witnesses) == 7
    configurations = []
    for cap, affine in witnesses:
        assert cap == 8 and len(affine) == 22
        points = {normal((x, y, 1)) for x, y in affine} | {(0, 1, 0)}
        assert len(points) == 23
        configurations.append(points)
    assert len({frozenset(s) for s in configurations}) == 7
    signatures = [point_signatures(s) for s in configurations]
    named = quadratic_representative()
    assert (
        len(
            all_projectivities(
                configurations[0], named, signatures[0], point_signatures(named)
            )
        )
        == 12
    )
    maps_to_first = []
    for s, sig in zip(configurations, signatures):
        maps = all_projectivities(s, configurations[0], sig, signatures[0])
        assert len(maps) == 12  # includes full stabilizer for the first configuration
        maps_to_first.append(maps[0])
    return maps_to_first


def quadratic_representative():
    """Three nonsquare rays and exactly the missing parallel directions."""
    nonsquares = set(range(1, Q)) - {i * i % Q for i in range(1, Q)}
    affine = {(0, 0)} | {(u, m * u % Q) for u in nonsquares for m in (0, 1, -1)}
    missing = {m for m in range(Q) if len({(y - m * x) % Q for x, y in affine}) < Q}
    assert missing == {0, 6, 7} and len({x for x, y in affine}) < Q
    return (
        {normal((x, y, 1)) for x, y in affine}
        | {(1, m, 0) for m in missing}
        | {(0, 1, 0)}
    )
