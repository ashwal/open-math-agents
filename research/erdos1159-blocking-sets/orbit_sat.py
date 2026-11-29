"""Encode invariant bounded blockers in a finite projective plane of prime order."""

import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path


def normalize(point, prime):
    first = next(coord for coord in point if coord)
    inv = pow(first, -1, prime)
    return tuple(coord * inv % prime for coord in point)


def incidence(prime):
    points = ([(1, a, b) for a in range(prime) for b in range(prime)]
              + [(0, 1, b) for b in range(prime)] + [(0, 0, 1)])
    lines = [
        tuple(i for i, p in enumerate(points) if sum(x * y for x, y in zip(p, normal)) % prime == 0)
        for normal in points
    ]
    assert len(set(lines)) == prime**2 + prime + 1
    assert all(len(line) == prime + 1 for line in lines)
    assert all(len(set(line) & set(other)) == 1 for line, other in combinations(lines, 2))
    return points, lines


def transform(point, prime, action, scale):
    x, y, z = point
    if action == 'homology':
        return normalize((x, y, z * scale % prime), prime)
    if prime != 13:
        raise ValueError('This Singer generator is for order 13')
    for _ in range(61):
        x, y, z = 2 * z % prime, x, (y + z) % prime
    return normalize((x, y, z), prime)


def orbits(points, prime, action, scale):
    index = {p: i for i, p in enumerate(points)}
    perm = [index[transform(p, prime, action, scale)] for p in points]
    assert sorted(perm) == list(range(len(points)))
    labels = [0] * len(points)
    groups = []
    for i in range(len(points)):
        if labels[i]:
            continue
        groups.append([])
        j = i
        while not labels[j]:
            labels[j] = len(groups)
            groups[-1].append(j)
            j = perm[j]
        assert j == i
    return labels, groups


def encode(lines, labels, cap):
    clauses = set()
    for line in lines:
        clauses.add(tuple(sorted({labels[p] for p in line})))
        for too_many in combinations(line, cap + 1):
            clauses.add(tuple(sorted({-labels[p] for p in too_many})))
    return sorted(clauses)


def verify_model(path, labels, lines, cap):
    selected = set()
    status = None
    for line in path.read_text().splitlines():
        if line.startswith('s '):
            status = line
        if line.startswith('v '):
            selected.update(int(v) for v in line.split()[1:] if int(v) > 0)
    if status != 's SATISFIABLE':
        raise ValueError(f'Expected a model, got {status}')
    chosen = {p for p, v in enumerate(labels) if v in selected}
    sizes = [len(chosen.intersection(line)) for line in lines]
    assert min(sizes) >= 1 and max(sizes) <= cap
    print(f'Checked {len(chosen)} selected points. Line-size histogram {dict(sorted(Counter(sizes).items()))}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--action', choices=['homology', 'singer'], default='homology')
    parser.add_argument('--prime', type=int, default=13)
    parser.add_argument('--scale', type=int, default=3)
    parser.add_argument('--cap', type=int, default=4)
    parser.add_argument('--verify-model', type=Path)
    args = parser.parse_args()
    assert args.prime >= 2 and all(args.prime % d for d in range(2, int(args.prime**0.5) + 1))
    assert 0 < args.scale < args.prime and 1 <= args.cap <= args.prime + 1
    points, lines = incidence(args.prime)
    labels, groups = orbits(points, args.prime, args.action, args.scale)
    if args.action == 'singer':
        assert len(groups) == 61 and all(len(g) == 3 for g in groups)
    clauses = encode(lines, labels, args.cap)
    with args.output.open('w') as out:
        out.write(f'p cnf {len(groups)} {len(clauses)}\n')
        for clause in clauses:
            out.write(' '.join(map(str, clause)) + ' 0\n')
    action_label = f'diag(1,1,{args.scale})' if args.action == 'homology' else 'Singer order 3'
    print(f'PG(2,{args.prime}), {action_label}, cap {args.cap}. '
          f'{len(points)} points, {len(lines)} lines, {len(groups)} orbits, {len(clauses)} clauses. '
          f'Orbit lengths and counts {dict(sorted(Counter(map(len, groups)).items()))}.')
    if args.verify_model:
        verify_model(args.verify_model, labels, lines, args.cap)


if __name__ == '__main__':
    main()
