"""Normalized homogeneous coordinates and incidence in PG(2,13)."""

q = 13
pts = (
    [(1, a, b) for a in range(q) for b in range(q)]
    + [(0, 1, a) for a in range(q)]
    + [(0, 0, 1)]
)
ix = {p: i for i, p in enumerate(pts)}


def norm(x):
    f = pow(next(v for v in x if v % q), q - 2, q)
    return tuple(v * f % q for v in x)


def cross(p, r):
    return (
        p[1] * r[2] - p[2] * r[1],
        p[2] * r[0] - p[0] * r[2],
        p[0] * r[1] - p[1] * r[0],
    )


def dot(p, r):
    return sum(x * y for x, y in zip(p, r)) % q
