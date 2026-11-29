from functools import cache
from itertools import combinations

P = 13


def product_linear(profile, drop=()):
    out = [1]
    for x, n in enumerate(profile):
        for _ in range(n - (drop[x] if drop else 0)):
            out = [(a + x * b) % P for a, b in zip([0] + out, out + [0])]
    return out


def valid_chart(k):
    return not any(product_linear(k)[11:13])


def profiles(tangents):
    for zeros in combinations(range(2, 13), tangents - 3):
        nonzero = sorted(set(range(2, 13)) - set(zeros))
        for n1, n2 in [(0, 4), (1, 2), (2, 0)] if tangents == 5 else [(0, 1)]:
            for single in combinations(nonzero, n1):
                for double in combinations(sorted(set(nonzero) - set(single)), n2):
                    yield tuple(
                        1
                        if x in single
                        else 2
                        if x in double
                        else 3
                        if x in nonzero
                        else 0
                        for x in range(13)
                    )


@cache
def transformations():
    # PGL2, with symbol 13 representing the point at infinity.
    out = set()
    for a in range(13):
        for b in range(13):
            for c in range(13):
                for d in range(13):
                    if (a * d - b * c) % 13 == 0 or next(
                        v for v in (a, b, c, d) if v
                    ) != 1:
                        continue

                    def frac(v, w):
                        return 13 if not w % 13 else (v * pow(w, -1, 13)) % 13

                    out.add(
                        tuple(
                            [frac(a * x + b, c * x + d) for x in range(13)]
                            + [frac(a, c)]
                        )
                    )
    assert len(out) == 2184
    return sorted(out)


def chart_orbits(tangents):
    candidates = list(profiles(tangents))
    assert len(candidates) == len(set(candidates)) == {5: 22770, 6: 1320}[tangents]
    survivors = {p for p in candidates if valid_chart(p)}
    assert len(survivors) == {5: 330, 6: 80}[tangents]
    groups = []
    while survivors:
        p = min(survivors)
        ext = p + (0,)
        orb = set()
        for g in transformations():
            t = tuple(ext[j] for j in g)
            if t[13] == t[0] == t[1] == 0:
                orb.add(t[:13])
        assert orb <= survivors
        groups.append((p, len(orb)))
        survivors -= orb
    return groups
