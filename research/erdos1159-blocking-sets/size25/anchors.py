"""Independent single-entry marginal filter with the shared secant already at infinity."""

from itertools import combinations
from math import prod


def middle_coefficient(row):
    a = [1] + [0] * 12
    for x, n in enumerate(row):
        for _ in range(n):
            a = [(x * v + (a[j - 1] if j else 0)) % 13 for j, v in enumerate(a)]
    return a[12]


def candidates(r):
    for t in (5, 6):
        for support in combinations(range(2, 13), 13 - t):
            deficit = 3 * len(support) - (25 - r)
            for singles in range(3):
                pairs = deficit - 2 * singles
                if pairs < 0 or singles + pairs > len(support):
                    continue
                for a in combinations(support, singles):
                    for b in combinations(sorted(set(support) - set(a)), pairs):
                        yield tuple(
                            1 if x in a else 2 if x in b else 3 if x in support else 0
                            for x in range(13)
                        )


def anchors():
    result = {}
    affine = [
        tuple((a * x + b) % 13 for x in range(13))
        for a in range(1, 13)
        for b in range(13)
    ]
    for r in (2, 3, 4):
        rows = list(candidates(r))
        assert len(set(rows)) == len(rows)
        pool = set()
        for t in rows:
            coeff = middle_coefficient(t)
            # deg of this univariate product is 21, 22, or 23.
            # Its sum of values is minus its degree-12 coefficient in F13.
            values = sum(
                prod(pow(x - e, k, 13) for x, k in enumerate(t) if k)
                for e, n0 in enumerate(t)
                if not n0
            )
            assert (coeff + values) % 13 == 0
            if coeff == 0:
                pool.add(t)
        n = len(pool)
        reps = []
        while pool:
            t = min(pool)
            orbit = {tuple(t[i] for i in g) for g in affine}
            normalized = {v for v in orbit if v[0] == v[1] == 0}
            assert normalized <= pool
            pool -= normalized
            reps.append(min(orbit))
        result[r] = sorted(reps)
        assert (len(rows), n, len(reps)) == {
            2: (1320, 180, 9),
            3: (5940, 390, 20),
            4: (18810, 1820, 91),
        }[r]
        print(
            "direct marginals for secant",
            r,
            "raw",
            len(rows),
            "surviving",
            n,
            "classes",
            len(reps),
        )
    return result
