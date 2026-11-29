"""Independent fixed-arrangement exclusion with only pencil-line loads and off-side residues."""

from plane import pts, ix, norm, dot
from itertools import product

board = list(product(range(13), repeat=2))


def fiber(direction, point):
    return (direction[0] * point[1] - direction[1] * point[0]) % 13


# Dual affine lines sorted by their directions and intercepts; also the line at infinity.
PEN = [{i for i, x in enumerate(pts) if dot(x, l) == 0} for l in pts]


def bits(indices):
    return sum(1 << i for i in indices)


def size(x):
    return x.bit_count()


def search(T, H, B):
    h = len(H)
    H = [tuple(d) for d in H]
    T = [tuple(p) for p in T]
    forbidden = [{fiber(d, t) for t in T} for d in H]
    cand = [
        ix[norm((*p, 1))]
        for p in board
        if all(fiber(d, p) not in bad for d, bad in zip(H, forbidden))
    ]
    if (
        h == 4
    ):  # One or two selected dual points may lie on the distinguished line at infinity.
        cand += [
            ix[tuple(d) + (0,)]
            for d in [(1, k) for k in range(13)] + [(0, 1)]
            if d not in H
        ]
    full = (1 << len(cand)) - 1
    constraints = [(full, 1 << 16)]
    for l, inc in enumerate(PEN):
        n = len(inc & set(B))
        M = bits(i for i, p in enumerate(cand) if p in inc)
        if n == 0:
            allowed = [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16]
        elif l == 182:
            allowed = [0] if h == 5 else [1, 2]
        elif any(ix[(*d, 0)] in inc for d in H):
            allowed = [1, 2] if n == 1 else [0]
        else:
            continue
        D = bits(k for k in allowed if k <= size(M))
        if not D:
            return False, 1
        constraints.append((M, D))
    nodes = 0

    def dfs(yes, av):
        nonlocal nodes
        nodes += 1
        while True:
            changed = False
            opts = 0
            best = 10**6
            for M, D in constraints:
                can = M & av
                cnt = size(can)
                k = size(M & yes)
                reach = D & ((1 << (k + cnt + 1)) - (1 << k))
                if not reach:
                    return False
                if cnt == 0:
                    continue
                lo = (reach & -reach).bit_length() - 1
                hi = reach.bit_length() - 1
                if hi == k:
                    av ^= can
                    changed = True
                elif lo == k + cnt:
                    yes |= can
                    av ^= can
                    changed = True
                    break
                elif not (reach >> k) & 1 and cnt < best:
                    best = cnt
                    opts = can
            if not changed:
                break
        if not opts:
            return True
        while opts:
            x = opts & -opts
            opts ^= x
            av ^= x
            if dfs(yes | x, av):
                return True
        return False

    return dfs(0, full), nodes
