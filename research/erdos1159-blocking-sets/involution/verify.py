"""Independent homogeneous geometry and finite orbit audit, followed by exact enumeration."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import hashlib
import json
import subprocess
import sys

Q = 13
RAYS = tuple(range(Q+1))
FULL = (1 << len(RAYS)) - 1
DIR = [(1,j) for j in range(Q)] + [(0,1)]
def mask(seq): return sum(1 << j for j in seq)
def members(bits): return (j for j in RAYS if (bits >> j) & 1)
def normalize(v):
    scale = pow(next(x % Q for x in v if x % Q), -1, Q)
    return tuple((x * scale) % Q for x in v)
def line_load(points, line):
    return sum(sum(x*y for x,y in zip(p,line)) % Q == 0 for p in points)
def affine_pair(j,k):
    x,y=DIR[j]
    return {(s*k*x % Q,s*k*y % Q,1) for s in (1,-1)}
def decode(axis,center,shells):
    points={(x,y,0) for j,(x,y) in enumerate(DIR) if (axis >> j) & 1}
    if center: points.add((0,0,1))
    for j,k in shells: points.update(affine_pair(j,k))
    return points

def geometry(exe):
    # Build all homogeneous points and lines independently of the C++ formula.
    objects={normalize(v) for v in product(range(Q),repeat=3) if any(v)}
    assert len(objects)==183
    assert all(line_load(objects,l)==14 for l in objects)
    mirror=lambda coeff: normalize((coeff[0],coeff[1],-coeff[2]))
    fixed={l for l in objects if mirror(l)==l}
    assert len(fixed)==15
    representatives=[normalize((-v,u,-b)) for u,v in DIR for b in range(1,7)]
    assert len(set(representatives))==84
    assert set(representatives).isdisjoint({mirror(l) for l in representatives})
    assert set(representatives)|{mirror(l) for l in representatives}|fixed==objects
    info=subprocess.check_output([exe,'--geometry'],text=True).splitlines()
    columns={(j,k):(high<<64)|low for j,k,high,low in (map(int,row.split()) for row in info)}
    assert len(info)==len(columns)==84
    for j in RAYS:
        union=0
        for k in range(1,7):
            pair=affine_pair(j,k)
            hits=[line_load(pair,l) for l in representatives]
            assert max(hits)==1 and sum(hits)==13
            assert hits==[line_load(pair,mirror(l)) for l in representatives]
            support=mask(h for h,n in enumerate(hits) if n)
            assert columns[j,k]==support and not (union & support)
            union|=support
        for i,line in enumerate(representatives):
            assert line_load({(*DIR[j],0)},line)==(i//6==j)
    # In the fixed pencil, ray j sees its own 2-points and its infinity point, plus center.
    radial=[normalize((-v,u,0)) for u,v in DIR]
    assert set(radial)|{(0,0,1)}==fixed
    for j,l in enumerate(radial):
        assert line_load({(0,0,1)},l)==1
        for i in RAYS:
            assert line_load({(*DIR[i],0)},l)==(i==j)
            for k in range(1,7): assert line_load(affine_pair(i,k),l)==2*(i==j)
    return objects

def projective_group():
    lookup={tuple(d):j for j,d in enumerate(DIR)}
    perms=set()
    for a,b,c,d in product(range(Q),repeat=4):
        if (a*d-b*c)%Q==0 or next(x for x in (a,b,c,d) if x)!=1: continue
        perm=tuple(lookup[normalize((a*x+b*y,c*x+d*y))] for x,y in DIR)
        assert set(perm)==set(RAYS)
        perms.add(perm)
    assert len(perms)==2184
    return sorted(perms)
def transform(bits,perm): return mask(perm[j] for j in members(bits))

def axis_orbits(group):
    output=[]
    for r in range(1,5):
        remaining={mask(a) for a in combinations(RAYS,r)}
        while remaining:
            a=min(remaining)
            images={transform(a,g) for g in group}
            assert images<=remaining
            stabilizer=[g for g in group if transform(a,g)==a]
            assert len(images)*len(stabilizer)==len(group)
            remaining-=images
            output.append((a,stabilizer))
    assert len(output)==6
    return output

@cache
def pair_budget(r,center,t,e):
    # t/e = number of extra pairs in marked/unmarked axis directions.
    base=1-center
    types=[(1,0)]*(r-t)+[(1,1)]*t+[(0,base)]*(14-r-e)+[(0,base+1)]*e
    pairs=sum(k for _,k in types)
    size=r+center+2*pairs
    # Sum over all lines of (load-1)(4-load) is nonnegative.
    if 4*14*size-4*183 < size*(size-1): return False
    fixed=[r]+[a+center+2*k for a,k in types]
    assert all(1<=x<=4 for x in fixed)
    target=(size*(size-1)-sum(x*(x-1) for x in fixed))//2
    choices=[]
    for a,k in types:
        total=pairs-k+6*a
        choices.append({sum(x*(x-1) for x in v) for v in LOADS if sum(v)==total})
    if any(not options for options in choices): return False
    if sum(map(min,choices))>target or sum(map(max,choices))<target: return False
    attained={0}
    for options in choices:
        attained={x+y for x in attained for y in options if x+y<=target}
    return target in attained

LOADS=list(combinations_with_replacement(range(1,5),6))
def all_profiles(axis,stabilizer):
    counts={0:0,1:0}
    unseen=set(range(FULL+1))
    reps=[]
    while unseen:
        b=min(unseen)
        orbit={transform(b,g) for g in stabilizer}
        assert orbit<=unseen
        unseen-=orbit
        for center in (0,1):
            counts[center]+=len(orbit)
            if not pair_budget(axis.bit_count(),center,(b&axis).bit_count(),(b&~axis).bit_count()): continue
            doubles=0 if center else b&~axis
            singles=b if center else (b&axis)|((~axis&~b)&FULL)
            reps.append((axis,center,4,singles,doubles))
    assert counts=={0:16384,1:16384}
    return reps

def run(exe,rows):
    inp=''.join(' '.join(map(str,row))+'\n' for row in rows)
    result=subprocess.run([exe],input=inp,capture_output=True,text=True,check=True).stdout.splitlines()
    assert len(rows)==len(result)
    return result

def main():
    if not __debug__: raise ValueError('Python assertions must be enabled')
    exe=sys.argv[1]
    objects=geometry(exe)
    print('Homogeneous geometry: 183 points and lines; 84 antipodal incidence columns checked.',flush=True)
    pos=json.loads(Path(__file__).with_name('positive.json').read_text())
    axis=mask(pos['axis_directions']); center=pos['center']
    points=decode(axis,center,pos['shells'])
    hist=Counter(line_load(points,l) for l in objects)
    assert len(points)==33 and min(hist)==1 and max(hist)==5 and sum(hist.values())==183
    assert {normalize(p) for p in points}=={normalize((x,y,-z)) for x,y,z in points}
    pc=Counter(j for j,_ in pos['shells'])
    positive=(axis,center,5,mask(j for j,n in pc.items() if n==1),mask(j for j,n in pc.items() if n==2))
    assert all(n<=2 for n in pc.values())
    ans=run(exe,[positive])[0].split()
    assert ans[0]=='SAT' and len(ans)==16
    masks=list(map(int,ans[2:]))
    found=decode(axis,center,[(j,k) for j in RAYS for k in range(1,7) if masks[j]&(1<<(k-1))])
    hist2=Counter(line_load(found,l) for l in objects)
    assert min(hist2)==1 and max(hist2)<=5
    print('Cap-five positive control (33 points), all-line histogram:',sorted(hist.items()),flush=True)
    group=projective_group();digest=hashlib.sha256(); total=Counter(); nodes=Counter()
    for axis,stabilizer in axis_orbits(group):
        rows=all_profiles(axis,stabilizer)
        results=run(exe,rows)
        local=Counter()
        for p,result in zip(rows,results):
            status,n,*tail=result.split()
            assert status=='UNSAT' and not tail,(p,result)
            c=p[1];local[c]+=1;total[c]+=1;nodes[c]+=int(n)
            digest.update((' '.join(map(str,p))+' '+result+'\n').encode())
        print('axis',list(members(axis)),'profile counts center off/on',local[0],local[1],flush=True)
    print('all profiles excluded, center off/on:',total[0],total[1],flush=True)
    print('tree nodes, center off/on:',nodes[0],nodes[1],flush=True)
    print('result sha256:',digest.hexdigest(),flush=True)

if __name__=='__main__': main()
