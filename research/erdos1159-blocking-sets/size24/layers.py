from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import prod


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
    def __init__(self, ks, level):
        self.level = level
        self.ks = ks
        self.n = len(ks)
        d = 23 - level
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

    def solve_means(self, prior):
        assert self.level == 1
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
