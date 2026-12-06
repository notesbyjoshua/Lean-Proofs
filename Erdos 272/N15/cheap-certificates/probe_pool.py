from collections import defaultdict
from itertools import product, combinations
import json
from pathlib import Path
import sys,time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

N=15
SCALE=65536
mode = sys.argv[1]
LEVEL = Path(sys.argv[2])
if mode not in ("lp", "dominance"):
    raise ValueError(mode)
BY_LEN={k:sorted({sum(1<<(a+i*d) for i in range(k)) for d in range(1,N)
                   for a in range(N-(k-1)*d)}) for k in range(1,N+1)}
APS=set().union(*BY_LEN.values())
REL=np.array([x in APS for x in range(1<<N)],dtype=np.bool_)
FEATURES=[0]+[x for k in (2,7,11,15) for x in BY_LEN[k]]
NEG=[x for k in (1,3,4,6,8,12,14) for x in BY_LEN[k]]

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def encode(row):
    return int.from_bytes(np.packbits(row,bitorder='little').tobytes(),'little')

def load(mask):
    lines=(LEVEL/'pools'/f'{mask}.txt').read_text().splitlines()
    n,num,raw,d=map(int,lines[0].split())
    data=[list(map(int,l.split())) for l in lines[1:1+n]]
    names={row[1]:i for i,row in enumerate(data)}
    requirements=[tuple(sorted(names[int(a)] for a in r.split())) for r in lines[1+n:]]
    assert len(requirements)==num
    return data,requirements,raw,d

def run_lp(mask):
    start=time.monotonic()
    data,requirements,raw,d=load(mask)
    masks=np.array([row[0] for row in data],dtype=np.int32)
    n=len(masks)
    mat=REL[masks[:,None]&masks]
    np.fill_diagonal(mat,False)
    adj=list(map(encode,mat))
    deg=mat.sum(axis=1)
    del mat
    buckets=defaultdict(list)
    for i,row in enumerate(data):
        for m in range(N):
            res=row[2+2*m]|(row[3+2*m]<<64)
            for j in bits(res):
                buckets[m,j].append(i)
    U={}
    def independent(C):
        C=tuple(sorted(C))
        if C in U:return
        U[C]=1
    for C in buckets.values():
        # Every centered resource used in this experiment must be an actual independent set.
        seen=0
        for v in C:
            assert not adj[v]&seen
            seen|=1<<v
        independent(C)
    for order in [np.lexsort((masks,-deg)),np.lexsort((-masks,-deg)),np.argsort(masks),
                  np.argsort(-masks),np.lexsort((masks,deg))]:
        left=(1<<n)-1
        for i in order:
            v=int(i)
            if not (left>>v&1):
                continue
            C=[]
            room=left
            for x in order:
                x=int(x)
                if room>>x&1:
                    C.append(x)
                    room &= ~(adj[x]|(1<<x))
                    left &= ~(1<<x)
                if not room:break
            independent(C)
    rqs=list(dict.fromkeys(requirements+[tuple(np.flatnonzero((masks&(1<<j))==0)) for j in range(N)]))
    if any(not C for C in rqs):return mask,n,'empty requirement',time.monotonic()-start
    D=[]
    if d==0:
        subcore=[c for j,c in enumerate(BY_LEN[7]) if mask>>j&1]
        Z=np.array([int(c) for c in FEATURES],dtype=np.int32)
        G=np.count_nonzero(masks[:,None]&Z==Z,axis=1) - np.count_nonzero(masks[:,None]&NEG==NEG,axis=1)
        isn=~REL[masks]
        assert np.all(G[isn]>0)
        P=(masks[:,None]&Z==Z).astype(np.int32)
        active=[0]+[i for i,c in enumerate(FEATURES) if c.bit_count()==2 or c in subcore]
        incidence={FEATURES[i]:P[:,i] for i in active}
        def direction(z,norm):
            sq=z*z
            coeff=np.zeros(n,dtype=np.int32)
            coeff[isn]=np.minimum(norm*SCALE,sq[isn]*((SCALE+G[isn]-1)//G[isn]))
            coeff[~isn]=norm*SCALE*(sq[~isn]!=0)
            ix=np.flatnonzero(coeff)
            D.append((ix,-coeff[ix]/(norm*SCALE)))
        for a in incidence:direction(incidence[a],1)
        for zs in product((-1,0,1),repeat=len(subcore)):
            first=next((p for p in zs if p),0)
            if first==1 and sum(bool(p) for p in zs)>1:
                direction(sum(z*incidence[c] for z,c in zip(zs,subcore)),sum(z*z for z in zs))
        for a in incidence:
            for c in subcore:
                if a!=c and a&c==a:
                    direction(incidence[a]-incidence[c],2)
    def model(spectral, extra=()):
        ii=[]; jj=[]; vals=[]; rhs=[]
        def row(ids,v,b):
            ii.extend([len(rhs)]*len(ids)); jj.extend(ids)
            vals.extend([v]*len(ids) if np.isscalar(v) else v)
            rhs.append(b)
        for C in U:row(C,1,1)
        for C in rqs:row(C,-1,-1)
        if spectral:
            for ids,v in D:row(ids,v,-1)
        for C in extra:row(C,1,1)
        return coo_matrix((vals,(ii,jj)),shape=(len(rhs),n)).tocsc(),rhs
    def solve(spectral,extra=()):
        A,b=model(spectral,extra)
        return linprog(-np.ones(n),A_ub=A,b_ub=b,bounds=(0,1),method='highs',options={'time_limit':20,'threads':1})
    r=solve(False)
    baseline=(-r.fun if r.success else r.message)
    r=solve(True) if D else r
    strengthened=(-r.fun if r.success else r.message)
    more=[]
    for j in range(8):
        if not r.success or -r.fun<110:break
        x=r.x
        order=np.lexsort((masks,deg,-x))
        added=False
        for h in range(30):
            eligible=(1<<n)-1
            picked=[]
            special=int(order[h])
            if x[special]<=0.0001:break
            candidates=np.concatenate(([special],order))
            mass=0.
            for v in candidates:
                v=int(v)
                if x[v]<=0.0001:continue
                if (eligible>>v)&1:
                    eligible &= ~(adj[v]|(1<<v))
                    picked.append(v)
                    mass+=x[v]
            C=tuple(sorted(picked))
            if mass>1.0001 and C not in U and C not in more:
                more.append(C)
                added=True
        if not added:break
        r=solve(True,more)
    report=(-r.fun if r.success else r.message)
    return mask,n,raw,d,round(baseline,4) if isinstance(baseline,float) else baseline,round(strengthened,4) if isinstance(strengthened,float) else strengthened,round(report,4) if isinstance(report,float) else report,len(more),round(time.monotonic()-start,2)

def greedy(adj,order,left):
    classes=[]
    while left:
        room=left
        C=0
        for v in order:
            if room>>v&1:
                C|=1<<v
                room &= ~(adj[v]|(1<<v))
            if not room:break
        left &= ~C
        classes.append(C)
    return classes

def run_dominance(mask):
    start=time.monotonic()
    data,requirements,raw,d=load(mask)
    masks=np.array([row[0] for row in data],dtype=np.int32)
    n=len(masks)
    mat=REL[masks[:,None]&masks]
    np.fill_diagonal(mat,False)
    adj=list(map(encode,mat))
    del mat
    sig=[0]*n
    for i,C in enumerate(requirements+[tuple(np.flatnonzero((masks&(1<<j))==0)) for j in range(N)]):
        for v in C:
            sig[v]|=1<<i
    live=(1<<n)-1
    deg=[x.bit_count() for x in adj]
    order=sorted(range(n),key=lambda i:(deg[i],sig[i].bit_count(),int(masks[i])))
    dominance=0
    for v in order:
        if not (live>>v&1):continue
        nbr=adj[v]&live
        degree=nbr.bit_count()
        for w in reversed(order):
            if deg[w]<degree:break
            if v==w or adj[v]>>w&1 or not (live>>w&1) or sig[v]&~sig[w]:
                continue
            if not nbr&~adj[w]:
                dominance+=1
                live^=1<<v
                break
    degree=[(x&live).bit_count() for x in adj]
    orders=[sorted(bits(live),key=lambda v:(-degree[v],(-1)**k*int(masks[v]))) for k in range(2)]
    orders.append(sorted(bits(live),key=lambda v:int(masks[v])))
    C=[greedy(adj,perm,live) for perm in orders]
    best=min(map(len,C))
    kcore=0
    for _ in range(8):
        old=live
        removes=0
        for v in bits(live):
            seen=(adj[v]|(1<<v))&live
            if seen.bit_count()<110 or any(sum(bool(cl&seen) for cl in cover)<110 for cover in C):
                removes|=1<<v
        kcore+=removes.bit_count()
        live&=~removes
        if live==old or not live:break
    return mask,n,dominance,best,kcore,live.bit_count(),round(time.monotonic()-start,2)

for mask in json.loads(Path(sys.argv[3]).read_text()):
    for _ in range(600):
        if (LEVEL/'pools'/f'{mask}.txt').exists():break
        time.sleep(.5)
    print((run_lp if mode=="lp" else run_dominance)(mask),flush=True)
