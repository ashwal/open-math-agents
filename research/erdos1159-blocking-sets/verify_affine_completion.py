"""Exhaustively compare the affine completion criterion with projective incidence."""

from itertools import combinations


def field_operations(q):
    if q in (2, 3, 5, 13):
        return (lambda a, b: (a + b) % q, lambda a, b: a * b % q)
    if q != 4:
        raise ValueError(q)

    def multiply(a, b):
        product = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
        return product ^ 7 if product & 4 else product

    return (lambda a, b: a ^ b, multiply)


def plane(q):
    add, mul = field_operations(q)
    classes = []
    for slope in range(q):
        classes.append([
            sum(1 << (q * add(mul(slope, x), b) + x) for x in range(q))
            for b in range(q)
        ])
    classes.append([sum(1 << (q * y + x) for y in range(q)) for x in range(q)])
    affine_size = q * q
    infinity = ((1 << (q + 1)) - 1) << affine_size
    lines = [infinity] + [
        line | (1 << (affine_size + direction))
        for direction, pencil in enumerate(classes) for line in pencil
    ]
    points = affine_size + q + 1
    assert len(set(lines)) == points
    assert all(line.bit_count() == q + 1 for line in lines)
    assert all((first & second).bit_count() == 1 for first, second in combinations(lines, 2))
    assert all(sum((line >> point) & 1 for line in lines) == q + 1 for point in range(points))
    return classes, lines


def exhaustive(q):
    classes, lines = plane(q)
    counts = [0] * (q + 2)
    all_directions = (1 << (q + 1)) - 1
    for affine in range(1 << (q * q)):
        loads = [[(affine & line).bit_count() for line in group] for group in classes]
        missed = sum(1 << d for d, pencil in enumerate(loads) if min(pencil) == 0)
        maxima = [max(pencil) for pencil in loads]
        # The candidate theorem prescribes which infinity points can and must be marked.
        safe_by_cap = [0] + [
            sum(1 << d for d, largest in enumerate(maxima) if largest < cap)
            for cap in range(1, q + 2)
        ]
        biggest = max(maxima)
        for marks in range(all_directions + 1):
            chosen = affine | (marks << (q * q))
            # Direct oracle includes the line at infinity and counts points on every line.
            actual = [(chosen & line).bit_count() for line in lines]
            low, high = min(actual), max(actual)
            marked_count = marks.bit_count()
            for cap in range(1, q + 2):
                expected = (biggest <= cap and 1 <= marked_count <= cap
                            and not (missed & ~marks) and not (marks & ~safe_by_cap[cap]))
                direct = 1 <= low and high <= cap
                assert expected == direct, (q, affine, marks, cap, actual)
                counts[cap] += direct
    number_of_sets = 1 << (q * q + q + 1)
    print(f'PG(2,{q}): {number_of_sets:,} projective point sets verified; '
          f'valid counts by inclusive cap 1 through {q + 1}: {counts[1:]}', flush=True)


if __name__ == '__main__':
    for order in (2, 3, 4):
        exhaustive(order)
