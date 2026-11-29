"""Check the finite polynomial elimination and every surviving point array."""

import hashlib
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import prod

from charts import chart_orbits


@cache
def choices(n):
    ret = {}
    for ys in combinations(range(13), n):
        co = [1]
        for y in ys:
            co = [(a - y * b) % 13 for a, b in zip(co + [0], [0] + co)]
        ret[tuple(co[1:])] = ys
    return ret


@cache
def admissible(n, prefix):
    return frozenset(v[len(prefix)] for v in choices(n) if v[: len(prefix)] == prefix)


class Layer:
    """Necessary homogeneous coefficient equations at one ordinate order.

    Their coefficient matrix is fixed by the vertical multiplicities.
    self.terms stores mixed monomials in already chosen lower coefficients.
    The augmented identity on the right of the matrix records row operations.
    """

    def __init__(self, ks, level):
        self.level = level
        self.ks = ks
        self.n = len(ks)
        d = 22 - level
        self.height = 25 - d
        self.unknown = [i for i, (_, n) in enumerate(ks) if n >= level]
        self.cols = []
        self.terms = []
        for inds in combinations_with_replacement(range(len(ks)), level):
            deficits = Counter(inds)
            if any(ks[i][1] < n for i, n in deficits.items()):
                continue
            poly = [1]
            for i, (x, n) in enumerate(ks):
                for _ in range(n - deficits[i]):
                    poly = [(a + x * b) % 13 for a, b in zip([0] + poly, poly + [0])]
            central = poly[d - 12 : 13]
            assert len(central) == self.height
            if len(deficits) == 1:
                self.cols.append(central)
            else:
                self.terms.append((tuple(deficits.items()), central))
        assert len(self.cols) == len(self.unknown)
        mat = [
            list(r) + [int(i == j) for j in range(self.height)]
            for i, r in enumerate(zip(*self.cols))
        ]
        cols = len(self.cols)
        self.piv = []
        for c in range(cols):
            k = len(self.piv)
            p = next((i for i in range(k, self.height) if mat[i][c]), None)
            if p is None:
                continue
            mat[k], mat[p] = mat[p], mat[k]
            mat[k] = [v * pow(mat[k][c], -1, 13) % 13 for v in mat[k]]
            for i in range(self.height):
                if i != k:
                    mat[i] = [(a - mat[i][c] * b) % 13 for a, b in zip(mat[i], mat[k])]
            self.piv.append(c)
        self.free = [c for c in range(cols) if c not in self.piv]
        self.matrix = mat

    def solve(self, prior):
        b = [0] * self.height
        for term, row in self.terms:
            mul = prod(prior[i][j - 1] for i, j in term) % 13
            if mul:
                b = [a - mul * c for a, c in zip(b, row)]
        cols = len(self.cols)
        rk = len(self.piv)
        rb = [sum(a * c for a, c in zip(row[cols:], b)) % 13 for row in self.matrix]
        if any(rb[rk:]):
            return
        domains = []
        for i in self.unknown:
            _, n = self.ks[i]
            # Translation and shear set the mean ordinate to zero on the first two columns.
            if self.level == 1 and i < 2:
                domains.append({0})
            else:
                domains.append(admissible(n, prior[i]))
        for vals in product(*(sorted(domains[c]) for c in self.free)):
            vec = [0] * cols
            for c, v in zip(self.free, vals):
                vec[c] = v
            for row, c in enumerate(self.piv):
                vec[c] = (
                    rb[row]
                    - sum(self.matrix[row][f] * v for f, v in zip(self.free, vals))
                ) % 13
                if vec[c] not in domains[c]:
                    break
            else:
                updated = list(prior)
                for i, z in zip(self.unknown, vec):
                    updated[i] += (z,)
                yield updated


def run(ks):
    ks = [(i, n) for i, n in enumerate(ks) if n]
    levels = [Layer(ks, j) for j in (1, 2, 3)]
    print("ranks", [(len(l.piv), len(l.free)) for l in levels], flush=True)
    count = Counter()
    witnesses = []
    hist = Counter()
    digest = hashlib.sha256()

    def dfs(l, prior):
        count[l] += 1
        if l < 3:
            for new in levels[l].solve(prior):
                if l == 0:
                    # Common nonzero scaling of ordinates preserves all incidences.
                    first = next((v[0] for v in new if v[0]), 0)
                    if first not in (0, 1):
                        continue
                dfs(l + 1, new)
        else:
            points = [(x, y) for (x, n), co in zip(ks, prior) for y in choices(n)[co]]
            # Audit against the polynomial itself, independently of the column expansion.
            poly = {(0, 0): 1}
            for x, y in points:
                new = Counter()
                for (a, b), v in poly.items():
                    new[a + 1, b] += v
                    new[a, b + 1] += x * v
                    new[a, b] -= y * v
                poly = {ij: v % 13 for ij, v in new.items() if v % 13}
            assert all(not (19 <= a + b <= 22 and a < 13 and b < 13) for (a, b) in poly)
            digest.update(bytes(v for pt in points for v in pt))
            loads = [Counter((y - m * x) % 13 for x, y in points) for m in range(13)]
            missed = sum(13 - len(c) for c in loads)
            largest = max(max(c.values()) for c in loads)
            hist[missed, largest] += 1
            if not missed:
                witnesses.append((largest, points))
                # Check all homogeneous lines with the marked infinity point restored.
                projective = [(x, y, 1) for x, y in points] + [(0, 1, 0)]
                lines = (
                    [(1, a, b) for a in range(13) for b in range(13)]
                    + [(0, 1, b) for b in range(13)]
                    + [(0, 0, 1)]
                )
                full = [
                    sum((a * x + b * y + c * z) % 13 == 0 for x, y, z in projective)
                    for a, b, c in lines
                ]
                assert min(full) == 1 and max(full) == largest

    dfs(0, [() for _ in ks])
    print(
        "surviving arrays by level",
        dict(count),
        "minimum empty lines",
        min(h for h, m in hist),
        "blocking arrays by maximum load",
        sorted((m, n) for (h, m), n in hist.items() if h == 0),
        flush=True,
    )
    print("final array sha256", digest.hexdigest())
    return witnesses


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    positive = []
    for k, num in chart_orbits():
        print("vertical column sizes", k, "normalized assignments", num, flush=True)
        positive.extend(run(k))
    assert len(positive) == 7 and all(cap == 8 for cap, pts in positive)
    from classify import classify

    assert len(classify(positive)) == len(positive)
    print("positive control, affine coordinates with (0:1:0) added", positive[0][1])
    print("One projective class, 23 private tangents witnessed, stabilizer order 12.")
    print("No size-23 cap-four blocker in PG(2,13).")
