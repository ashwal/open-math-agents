"""Points and lines of PG(2,13) in normalized homogeneous coordinates."""

from itertools import product

PLANE = (
    [(1, y, z) for y, z in product(range(13), repeat=2)]
    + [(0, 1, z) for z in range(13)]
    + [(0, 0, 1)]
)
LINES = [
    tuple(i for i, P in enumerate(PLANE) if sum(x * y for x, y in zip(P, L)) % 13 == 0)
    for L in PLANE
]
