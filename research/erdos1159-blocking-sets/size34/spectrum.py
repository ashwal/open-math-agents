"""Check exact integer certificates for possible two-secant counts at size 34."""

from functools import cache
import json
from pathlib import Path


def pencil_types(two, three):
    spectrum = (77 - two // 3, two, three, 81 + two // 3)
    candidates = []
    for marked in (0, 1):
        for a in range(min(two, 14) + 1):
            for b in range(min(three, 14 - a) + 1):
                remainder = 20 + 13 * marked - a - 2 * b
                if remainder < 0 or remainder % 3:
                    continue
                four = remainder // 3
                counts = (14 - a - b - four, a, b, four)
                if all(0 <= value <= total for value, total in zip(counts, spectrum)):
                    candidates.append((marked, counts))
    return spectrum, candidates


def retain_line_supported(candidates, spectrum):
    """Every point on a line needs 13 other point types compatible with its load."""
    while True:
        impossible = set()
        for index, number_of_lines in enumerate(spectrum):
            if not number_of_lines:
                continue
            total_two = spectrum[1] + 13 * (index == 1)
            total_three = spectrum[2] + 13 * (index == 2)
            available = [
                [h for mark, h in candidates if mark == v and h[index]] for v in (0, 1)
            ]

            @cache
            def can_complete(exterior, marked, two, three):
                if min(exterior, marked, two, three) < 0:
                    return False
                if exterior + marked == 0:
                    return two == three == 0
                use_marked = int(marked > 0)
                return any(
                    can_complete(
                        exterior - (1 - use_marked),
                        marked - use_marked,
                        two - h[1],
                        three - h[2],
                    )
                    for h in available[use_marked]
                )

            for mark, types in enumerate(available):
                for h in types:
                    if not can_complete(
                        13 - index - (1 - mark),
                        index + 1 - mark,
                        total_two - h[1],
                        total_three - h[2],
                    ):
                        impossible.add((mark, h))
            can_complete.cache_clear()
        if not impossible:
            return candidates
        candidates = [entry for entry in candidates if entry not in impossible]


def choose_two(n):
    return n * (n - 1) // 2


def rows_and_totals(two):
    three = 25 - two
    spectrum, candidates = pencil_types(two, three)
    if two == 21:
        candidates = retain_line_supported(candidates, spectrum)
    rows = []
    for marked, (_, a, b, _) in candidates:
        flags = [0, 0, 0, 1, a, b] if marked else [1, a, b, 0, 0, 0]
        rows.append(flags + [choose_two(a), a * b, choose_two(b)])
    totals = [
        149,
        12 * two,
        11 * three,
        34,
        2 * two,
        3 * three,
        choose_two(two),
        two * three,
        choose_two(three),
    ]
    return rows, totals


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def verify():
    path = Path(__file__).with_name("spectrum34_multipliers.json")
    certificates = {int(k): v for k, v in json.loads(path.read_text()).items()}
    assert set(certificates) == {0, 12, 15, 18, 21, 24}
    for two, multiplier in sorted(certificates.items()):
        rows, totals = rows_and_totals(two)
        assert len(multiplier) == 9 and all(type(x) is int for x in multiplier)
        assert all(dot(row, multiplier) >= 0 for row in rows)
        global_score = dot(totals, multiplier)
        assert global_score < 0
        print(
            f"{two} two-secants: {len(rows)} point types, global score {global_score}"
        )
    possible = sorted(set(range(0, 26, 3)) - certificates.keys())
    assert possible == [3, 6, 9]
    print("Possible two-secant counts in an abstract plane:", possible)


if __name__ == "__main__":
    verify()
