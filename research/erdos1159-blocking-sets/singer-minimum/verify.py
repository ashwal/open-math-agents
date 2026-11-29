"""Reconstruct two Singer enumerations from homogeneous points, then check all optimum masks."""
from collections import Counter
from itertools import product, combinations
import subprocess
import sys

q=13
def norm(p):
    inv=pow(next(x%q for x in p if x%q),-1,q)
    return tuple(x*inv%q for x in p)
PG={norm(v) for v in product(range(q),repeat=3) if any(v)}
assert len(PG)==183
def hit(p,l): return sum(a*b for a,b in zip(p,l))%q==0
def basis_orbits(step):
    points=[]; v=(1,0,0)
    for i in range(183):
        points.append(v);v=norm(step(*v))
    assert v==points[0] and set(points)==PG
    return [points[i::61] for i in range(61)]

def exercise(title,step):
    orbits=basis_orbits(step)
    rows=Counter(tuple(sum(hit(p,l) for p in orb) for orb in orbits) for l in PG)
    assert len(rows)==61 and set(rows.values())=={3}
    assert all(sum(r)==14 and max(r)==2 for r in rows)
    matrix=''.join(''.join(map(str,r))+'\n' for r in sorted(rows))
    solutions=[]
    for limit in (6,7):
        lines=subprocess.run([sys.argv[1],str(limit)],input=matrix,text=True,
                             capture_output=True,check=True).stdout.splitlines()
        assert lines[-1].split()[0]=='nodes'
        masks=[int(l.split()[1]) for l in lines[:-1] if l.startswith('mask ')]
        assert len(masks)==len(set(masks))==len(lines)-1
        if limit==6: assert masks==[]
        else:
            assert len(masks)==61 and all(m.bit_count()==7 for m in masks)
            solutions=masks
        print(title,'orbit limit',limit,'witnesses',len(masks),lines[-1])
    # Pick the lexicographically first tuple of indices among all solutions.
    def indices(m): return tuple(i for i in range(61) if (m>>i)&1)
    selected=min(indices(m) for m in solutions)
    assert {sum(1<<((i+j)%61) for i in selected) for j in range(61)}==set(solutions)
    for m in solutions:
        points={p for j in indices(m) for p in orbits[j]}
        assert len(points)==21
        intersections=[[p for p in points if hit(p,l)] for l in PG]
        hist=Counter(map(len,intersections))
        assert hist=={1:126,2:36,4:9,5:12}
        tangents=Counter(line[0] for line in intersections if len(line)==1)
        assert set(tangents)==points and set(tangents.values())=={6}
    # Identify the classical configuration geometrically, using the first representative.
    points={p for j in selected for p in orbits[j]}
    rich=[l for l in PG if sum(hit(p,l) for p in points)==5]
    core={p for p in points if sum(hit(p,l) for l in rich)==4}
    assert len(core)==9 and len(rich)==12
    triples=[{p for p in core if hit(p,l)} for l in rich]
    assert all(len(t)==3 for t in triples)
    assert all(sum(a in t and b in t for t in triples)==1 for a,b in combinations(core,2))
    classes={frozenset(j for j,u in enumerate(triples) if i==j or t.isdisjoint(u))
             for i,t in enumerate(triples)}
    assert len(classes)==4 and all(len(c)==3 for c in classes)
    assert sorted(j for c in classes for j in c)==list(range(12))
    extra=set()
    for c in classes:
        for i,j in combinations(c,2):
            meet=[p for p in PG if hit(p,rich[i]) and hit(p,rich[j])]
            assert len(meet)==1
            extra.update(meet)
    assert extra==points-core
    print(title,'minimum indices',selected,'histogram 126,36,0,9,12; six private tangents per point')

if __name__=='__main__':
    if not __debug__: raise ValueError('assertions required')
    exercise('March 2026',lambda x,y,z:(7*z,x+12*z,y))
    exercise('prior coordinate convention',lambda x,y,z:(2*z,x,y+z))
