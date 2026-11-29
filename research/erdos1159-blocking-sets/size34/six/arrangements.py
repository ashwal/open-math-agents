"""Projective representatives of six bisecants satisfying the side-weight condition."""

from itertools import combinations, permutations
import json, collections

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


frame = tuple(sorted(ix[p] for p in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]))


def transform(F, B):
    a, b, c, d = (pts[i] for i in F)
    rows = [cross(b, c), cross(c, a), cross(a, b)]
    z = [dot(row, d) for row in rows]
    if not dot(rows[0], a) or 0 in z:
        return None
    piv = [pow(t, -1, q) for t in z]
    return tuple(
        sorted(ix[norm([s * dot(row, pts[i]) for s, row in zip(piv, rows)])] for i in B)
    )


def orbit(B):
    return {k for F in permutations(B, 4) if (k := transform(F, B)) is not None}


PENCE = [{i for i, l in enumerate(pts) if dot(l, p) == 0} for p in pts]


def eligible(B):
    triples = []
    for pen in PENCE:
        a = pen.intersection(B)
        if len(a) >= 4:
            return False
        if len(a) == 3:
            triples.append(a)
    return all(not (t & u) for t, u in combinations(triples, 2))


def partitions(B):
    M = [tuple(i for i in B if i in pen) for pen in PENCE]
    mandatory = [(m, p) for p, m in enumerate(M) if len(m) == 3]
    used = {i for m, p in mandatory for i in m}
    rem = set(B) - used

    def recur(remaining):
        if not remaining:
            yield []
            return
        i = min(remaining)
        rest = remaining - {i}
        for z in recur(rest):
            yield [([i], None)] + z
        for j in sorted(rest):
            p = next(p for p, m in enumerate(M) if i in m and j in m)
            assert len(M[p]) == 2
            for z in recur(rest - {j}):
                yield [([i, j], p)] + z

    for r in recur(rem):
        yield mandatory + r


if __name__ == "__main__":
    left = {
        tuple(sorted(frame + ab))
        for ab in combinations(set(range(183)) - set(frame), 2)
    }
    reps = []
    count = collections.Counter()
    while left:
        B = min(left)
        o = orbit(B)
        assert o <= left
        left -= o
        if eligible(B):
            parts = list(partitions(B))
            reps.append([B, len(o), parts])
            count[len(parts)] += 1
    print(
        len(reps),
        "eligible projective arrangements",
        dict(count),
        "unreduced partitions",
        sum(len(p) for _, _, p in reps),
    )
    json.dump(reps, open("arrangements.json", "w"))
