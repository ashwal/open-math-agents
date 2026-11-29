"""Independent cardinality CNF for the six-line case. All geometry is evaluated over F_13."""

from geometry import LINES


class CNF:
    """A sequential counter stores whether at least j signed input literals hold."""

    def __init__(self):
        self.next_var = 1
        self.clauses = [[1]]  # Literal 1 supplies a fixed truth value.
        self.true = 1
        self.false = -1

    def var(self):
        self.next_var += 1
        return self.next_var

    def clause(self, *lits):
        if self.true in lits:
            return
        a = set(lits) - {self.false}
        if any(-v in a for v in a):
            return
        self.clauses.append(sorted(a))

    def thresholds(self, literals, cap=None):
        # Return t[j] := at least j of the given signed literals are true.
        if cap is None:
            cap = len(literals)
        maximum = min(cap, len(literals))
        previous = [self.true] + [self.false] * maximum
        for i, x in enumerate(literals, 1):
            upto = min(i, maximum)
            current = (
                [self.true]
                + [self.var() for j in range(upto)]
                + [self.false] * (maximum - upto)
            )
            for j in range(1, upto + 1):
                # v iff previous[j] or (x and previous[j-1]).
                a, b, v = previous[j], previous[j - 1], current[j]
                self.clause(-a, v)
                self.clause(-b, -x, v)
                self.clause(-v, a, b)
                self.clause(-v, a, x)
            previous = current
        return previous + [self.false]

    def exact(self, k, lits):
        row = self.thresholds(lits, k + 1)
        if k > len(lits):
            self.clause()
        else:
            self.clause(row[k])
            self.clause(-row[k + 1])

    def atmost(self, k, lits):
        if k < len(lits):
            row = self.thresholds(lits, k + 1)
            self.clause(-row[k + 1])

    def text(self):
        return f"p cnf {self.next_var} {len(self.clauses)}\n" + "".join(
            " ".join(map(str, line)) + " 0\n" for line in self.clauses
        )


def encode(job):
    _, base, groups, distinguished, _ = job
    B, forced = set(base), set(distinguished)
    singles = {g[0] for g in groups if len(g) == 1}
    side = [{l for l in B if p in LINES[l]} for p in range(183)]
    blocked = {p for p, a in enumerate(side) if len(a) == 2 and p not in forced}
    f = CNF()
    C = {l: f.var() for l in range(183) if l not in B and blocked.isdisjoint(LINES[l])}
    S = [f.var() for _ in range(183)]
    heavy = {}
    budget = 6 - len(groups)
    cost = []
    for p, lines in enumerate(side):
        a = len(lines)
        incident = [v for l, v in C.items() if p in LINES[l]]
        g = f.thresholds(incident)

        def at(k):
            return g[k] if k < len(g) else f.false

        if not a:
            allowed = {0, 1, 3, 4}
            if budget >= 1:
                allowed |= {6, 7}
                cost.append(at(6))
            if budget >= 3:
                allowed |= {9, 10}
                cost.extend([at(9)] * 2)
        elif a >= 2 or not lines <= singles:
            high = 4 + 3 * (p in forced) - 2 * a
            allowed = {high - 1, high}
        else:
            allowed = {1, 2, 4, 5}
            heavy[p] = at(4)
        for k in range(len(incident) + 1):
            # An exact k is the conjunction g[k] and not g[k+1].
            if k in allowed:
                f.clause(-g[k], g[k + 1], S[p] if (k - a) % 3 == 0 else -S[p])
            else:
                f.clause(-g[k], g[k + 1])
    f.atmost(budget, cost)
    for l in B:
        f.exact(2, [S[p] for p in LINES[l]])
        if l in singles:
            f.exact(1, [v for p, v in heavy.items() if p in LINES[l]])
    f.exact(19, list(C.values()))
    f.exact(34, S)
    return f
