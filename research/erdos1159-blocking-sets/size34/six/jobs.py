from collections import Counter
from itertools import permutations
import json
from arrangements import PENCE, transform


def stabilize(B):
    return [
        dict(zip(B, [transform(F, [i])[0] for i in B]))
        for F in permutations(B, 4)
        if transform(F, B) == tuple(B)
    ]


def code(part):
    return tuple(sorted(tuple(sorted(g)) for g in part))


if __name__ == "__main__":
    jobs = []
    for bidx, (B, n, parts) in enumerate(json.load(open("arrangements.json"))):
        stab = stabilize(B)
        left = {code([pair[0] for pair in v]) for v in parts}
        while left:
            p = min(left)
            orb = {code([[a[i] for i in g] for g in p]) for a in stab}
            assert orb <= left
            left -= orb
            forced = [
                next(i for i, pen in enumerate(PENCE) if set(g) <= pen)
                for g in p
                if len(g) > 1
            ]
            jobs.append([bidx, B, p, forced, len(orb)])
    json.dump(jobs, open("jobs.json", "w"))
    print(
        len(jobs), Counter(len([g for g in p if len(g) == 1]) for _, _, p, _, _ in jobs)
    )
