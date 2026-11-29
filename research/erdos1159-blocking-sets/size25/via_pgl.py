from charts import chart_orbits, transformations


def anchors():
    G = transformations()
    pool = {1: set(), 2: set(), 3: set()}
    A = [g for g in G if g[13] == 13]
    for tangents in [5, 6]:
        for p, _ in chart_orbits(tangents):
            ext = p + (0,)
            for g in G:
                out = tuple(ext[j] for j in g)
                if out[-1]:
                    pool[out[-1]].add(out[:-1])
    result = {}
    for r in [2, 3, 4]:
        rest = pool[r - 1]
        reps = []
        while rest:
            p = min(rest)
            o = {tuple(p[j] for j in g[:13]) for g in A}
            assert o <= rest
            rest -= o
            reps.append(p)
        assert len(reps) == {2: 9, 3: 20, 4: 91}[r]
        result[r] = reps
    return result


if __name__ == "__main__":
    for r, p in anchors().items():
        print(r, len(p), len(p) * (len(p) + 1) // 2)
