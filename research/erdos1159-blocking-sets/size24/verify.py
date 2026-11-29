"""Enumerate the two tangent counts and audit every final array as points."""

import sys
from collections import Counter
from hashlib import sha256
from itertools import chain
from math import prod
from subprocess import run

from charts import chart_orbits
from layers import Layer


def equations(layer, prior):
    b = [0] * layer.height
    for term, row in layer.terms:
        mul = prod(prior[i][j - 1] for i, j in term) % 13
        b = [a - mul * c for a, c in zip(b, row)]
    n = len(layer.cols)
    rk = len(layer.piv)
    rb = [sum(a * c for a, c in zip(row[n:], b)) % 13 for row in layer.matrix]
    expr = [[0] * (1 + len(layer.free)) for _ in prior]
    for i, c in enumerate(layer.free):
        expr[layer.unknown[c]][i + 1] = 1
    for i, c in enumerate(layer.piv):
        expr[layer.unknown[c]] = [rb[i]] + [
            -layer.matrix[i][j] % 13 for j in layer.free
        ]
    return expr, rb[rk:]


def prepare(ks):
    ks = [(i, n) for i, n in enumerate(ks) if n]
    levels = [Layer(ks, j) for j in (1, 2, 3)]
    out = []
    num = 0
    for a in levels[0].solve_means([() for _ in ks]):
        if next((z[0] for z in a if z[0]), 0) not in (0, 1):
            continue
        B, rb = equations(levels[1], a)
        if any(rb):
            continue
        n = len(ks)
        nu, nv = len(levels[1].free), len(levels[2].free)
        C, E = [], []
        for i in range(nu + 1):
            b = [(row[0] + (row[i] if i else 0)) % 13 for row in B]
            co, res = equations(levels[2], [p + (q,) for p, q in zip(a, b)])
            C.append(co)
            E.append(res)

        def affine(v):
            return [v[0]] + [(w - v[0]) % 13 for w in v[1:]]

        coeff = [affine([c[j][0] for c in C]) for j in range(n)]
        residual = [affine(row) for row in zip(*E)]
        vcoeff = [r[1:] for r in C[0]]
        for co in C:
            assert [r[1:] for r in co] == vcoeff
        fields = [
            (n, nu, nv, len(residual)),
            [(v) for (x, m), (f,) in zip(ks, a) for v in (x, m, f)],
            [levels[1].unknown[k] for k in levels[1].free],
            [levels[2].unknown[k] for k in levels[2].free],
            *B,
            *coeff,
            *vcoeff,
            *residual,
        ]
        out.append(" ".join(map(str, chain.from_iterable(fields))))
        num += 1
    return num, "\n".join(out) + "\n"


def audit(chart, log):
    xs = [x for x, n in enumerate(chart) if n]
    totals = Counter()
    digest = sha256()
    least = 169
    values = []
    for row in log.splitlines():
        if not row.startswith("array "):
            continue
        masks = list(map(int, row.split()[1:]))
        assert len(masks) == len(xs)
        assert all(
            0 < m < 8192 and m.bit_count() == chart[x] for x, m in zip(xs, masks)
        )
        pts = [(x, y) for x, mask in zip(xs, masks) for y in range(13) if mask >> y & 1]
        assert len(pts) == 23
        digest.update(bytes(c for pt in pts for c in pt))
        lines = [Counter((y - m * x) % 13 for x, y in pts) for m in range(13)]
        holes = sum(13 - len(counts) for counts in lines)
        least = min(least, holes)
        if not holes:
            cap = max(max(n.values()) for n in lines)
            totals[cap] += 1
            # Recheck the actual projective coordinates using homogeneous dot products.
            homogeneous = [(x, y, 1) for x, y in pts] + [(0, 1, 0)]
            all_lines = (
                [(1, a, b) for a in range(13) for b in range(13)]
                + [(0, 1, b) for b in range(13)]
                + [(0, 0, 1)]
            )
            loads = [
                sum((a * x + b * y + c * z) % 13 == 0 for x, y, z in homogeneous)
                for a, b, c in all_lines
            ]
            assert min(loads) == 1 and max(loads) == cap
            values.append((cap, pts))
    summary = log.splitlines()[-1].split()
    assert summary[:1] == ["second"] and summary[2] == "third"
    leaves = int(summary[3])
    assert leaves == len(log.splitlines()) - 1
    assert dict(totals) == {
        int(key[3:]): int(n) for key, n in zip(summary[4::2], summary[5::2])
    }
    return (
        int(summary[1]),
        leaves,
        sorted(totals.items()),
        least,
        digest.hexdigest(),
        values,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    from classify24 import classify24

    all_blockers = []
    for tangents in (6, 5):
        for k, r in chart_orbits(tangents):
            n, inp = prepare(k)
            p = run(
                [sys.argv[1]], input=inp, text=True, capture_output=True, check=True
            )
            second, leaves, blocked, least, digest, witnesses = audit(k, p.stdout)
            print(
                "tangents",
                tangents,
                "vertical multiplicities",
                k,
                "normalized charts",
                r,
                flush=True,
            )
            print(
                "compatible first assignments",
                n,
                "second",
                second,
                "third",
                leaves,
                "blocking arrays by cap",
                blocked,
                "least holes",
                least,
                flush=True,
            )
            print("array sha256", digest, flush=True)
            assert all(cap in (8, 9) for cap, points in witnesses)
            all_blockers.extend(witnesses)
    classify24(all_blockers)
    print("No size-24 cap-four blocker in PG(2,13).")
