"""Independent homogeneous geometry and positive controls from a classical 21-set."""

from itertools import product, combinations
from collections import Counter


def norm(p):
    k = pow(next(x % 13 for x in p if x % 13), -1, 13)
    return tuple(x * k % 13 for x in p)


PG = {norm(p) for p in product(range(13), repeat=3) if any(p)}


def hit(p, l):
    return sum(x * y for x, y in zip(p, l)) % 13 == 0


def det(a, b, c):
    return (
        sum(
            a[i] * (b[(i + 1) % 3] * c[(i + 2) % 3] - b[(i + 2) % 3] * c[(i + 1) % 3])
            for i in range(3)
        )
        % 13
    )


def witness():
    ids = {0, 1, 2, 14, 15, 48, 49}
    w = set()
    p = (1, 0, 0)
    for i in range(183):
        if i % 61 in ids:
            w.add(p)
        x, y, z = p
        p = norm((7 * z, x + 12 * z, y))
    assert len(w) == 21
    return w


def rooted(w, r):
    h = next(l for l in sorted(PG) if sum(hit(p, l) for p in w) == r)
    p, q = sorted(p for p in w if hit(p, h))[:2]
    o = next(v for v in sorted(PG) if det(p, q, v))
    # The coordinates in the basis (p,q,o), up to a common scalar, by Cramer's rule.
    bound = [norm((det(v, q, o), det(p, v, o), det(p, q, v))) for v in w]
    affine = [
        (x * pow(z, -1, 13) % 13, y * pow(z, -1, 13) % 13) for x, y, z in bound if z
    ]
    rx = [sum(x == j for x, y in affine) for j in range(13)]
    ry = [sum(y == j for x, y in affine) for j in range(13)]
    return tuple(rx), tuple(ry)


def assess(rx, ry, size, cap, mask):
    cells = [(x, y, 1) for x, n in enumerate(rx) if n for y, m in enumerate(ry) if m]
    choices = cells + [(1, m, 0) for m in range(1, 13)]
    w = {(1, 0, 0), (0, 1, 0)} | {p for j, p in enumerate(choices) if mask >> j & 1}
    assert len(w) == size and not (mask >> len(choices))
    assert tuple(sum(p[0] == x and p[2] == 1 for p in w) for x in range(13)) == rx
    assert tuple(sum(p[1] == y and p[2] == 1 for p in w) for y in range(13)) == ry
    loads = [sum(hit(p, l) for p in w) for l in PG]
    assert len(loads) == 183 and min(loads) >= 1 and max(loads) <= cap
    return sorted(Counter(loads).items())


def samples():
    w = witness()
    yield len(w), 5, 2, rooted(w, 2)
    yield len(w), 5, 4, rooted(w, 4)
    w = w | {
        next(
            p
            for p in sorted(PG - w)
            if all(not hit(p, l) for l in PG if sum(hit(z, l) for z in w) == 5)
        )
    }
    assert max(sum(hit(z, l) for z in w) for l in PG) == 5
    yield len(w), 5, 3, rooted(w, 3)
