"""Enumerate high-concurrence bisecant arrangements in dual affine coordinates."""

from itertools import combinations, permutations, product
from plane import pts, ix, norm

q = 13
O = (0, 0)
X = (1, 0)
Y = (0, 1)
directions = [(1, d) for d in range(q)] + [(0, 1)]


def sub(p, a):
    return tuple((v - w) % q for v, w in zip(p, a))


def det(a, b):
    return (a[0] * b[1] - a[1] * b[0]) % q


def direction(a):
    f = pow(next(v for v in a if v), -1, q)
    return tuple(v * f % q for v in a)


def transform3(p, a, b, c):
    x, y = sub(b, a), sub(c, a)
    d = pow(det(x, y), -1, q)
    v = sub(p, a)
    return det(v, y) * d % q, det(x, v) * d % q


def normalize(T):
    out = {}
    if any(det(sub(b, a), sub(c, a)) for a, b, c in combinations(T, 3)):
        for a, b, c in permutations(T, 3):
            if not det(sub(b, a), sub(c, a)):
                continue
            f = lambda v: transform3(v, a, b, c)
            R = tuple(sorted(f(x) for x in T))
            M = tuple(direction(sub(f(z), f(O))) for z in directions)
            out.setdefault(R, set()).add(M)
    else:
        for a, b in permutations(T, 2):
            for c in product(range(q), repeat=2):
                if not det(sub(b, a), sub(c, a)):
                    continue
                f = lambda v: transform3(v, a, b, c)
                R = tuple(sorted(f(x) for x in T))
                M = tuple(direction(sub(f(z), f(O))) for z in directions)
                out.setdefault(R, set()).add(M)
    return out


def arrangements(height):
    if height == 4:
        other = set(product(range(q), repeat=2)) - {O, X, Y}
        residual = {tuple(sorted((O, X, Y, *pair))) for pair in combinations(other, 2)}
    elif height == 5:
        residual = {
            tuple(sorted((O, X, Y, p)))
            for p in product(range(q), repeat=2)
            if p not in (O, X, Y)
        }
        residual |= {
            tuple(sorted((O, X, (a, 0), (b, 0))))
            for a, b in combinations(range(2, q), 2)
        }
    else:
        raise ValueError("Expected concurrence four or five")
    while residual:
        points = min(residual)
        images = normalize(points)
        assert images.keys() <= residual
        residual -= images.keys()
        forbidden = {direction(sub(a, b)) for a, b in combinations(points, 2)}
        sides = set(combinations(sorted(set(directions) - forbidden), height))
        while sides:
            H = min(sides)
            orbit = {
                tuple(sorted(M[directions.index(z)] for z in H)) for M in images[points]
            }
            assert orbit <= sides
            sides -= orbit
            B = [ix[norm((u, v, 1))] for u, v in points] + [
                ix[norm((u, v, 0))] for u, v in H
            ]
            yield points, H, B, len(orbit)
