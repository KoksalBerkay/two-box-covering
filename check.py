from fractions import Fraction as F
from random import Random
from itertools import combinations, product
from math import comb, prod

Q=F(9,25)

def params(us):
    n=len(us)
    delta=F(2,2*n+1)
    return delta,(F(1,n)-delta)/2

def construct(us,b,c,tagged):
    delta,tau=params(us)
    def a(t): return F(11,20)+t/10
    def h(t): return (Q-c-b*t)/(t+b)
    zs=F(18,25)
    pts=[(0,0),(1,1),(a(delta/2),0),(0,h(F(13,20)))]
    for i,u in enumerate([F(0),*us,F(1)]):
        tag=i*tau/(len(us)+2) if tagged else 0
        zeta=zs+(u+tag)/100
        eta=zs+(u-delta+tag)/100
        pts.extend([(1-zeta,h(a(u))),(a(u+delta),1-h(eta))])
    return pts

def cover(points,score,cap):
    # This checker uses only point coordinates. Opposite corners force
    # different boxes. Enumerate both first coordinates of the southwest
    # box's tight corner; take the tight northeast box of the remainder.
    d=len(points[0])
    coords=[sorted(set(p[i] for p in points)) for i in range(d)]
    boxmax=[max(x) for x in coords]
    for corner in product(*coords):
        if score(corner)>cap: continue
        remain=[p for p in points if any(x>y for x,y in zip(p,corner))]
        if not remain or score(tuple(boxmax[i]-min(r[i] for r in remain) for i in range(d)))<=cap:
            return True
    return False

def enumerate_cases():
    r=Random(512903)
    rows=[]
    for n in range(2,10):
        delta,tau=params([0]*n)
        rows.append([F(i,n+1) for i in range(1,n+1)])
        rows.append([F(1,2)]*n)
        rows.append([delta,*[delta+F(i,n+1)*(1-delta) for i in range(1,n)]])
        rows.append([delta+tau,*[delta+tau+F(i,n+1)*(1-delta-tau) for i in range(1,n)]])
    out=[list(row) for row in rows]
    for _ in range(768):
        n=r.randrange(2,10)
        mode=r.randrange(3)
        if mode==0:
            vals=[F(r.randrange(1,31),31) for _ in range(n)]
        elif mode==1:
            vals=[F(i, n+1)+F(r.randrange(-6,7), 150*(n+1)) for i in range(1,n+1)]
        else:
            vals=[F(r.randrange(1,12),12) for _ in range(n)]
        r.shuffle(vals)
        out.append(vals)
    return out

def main():
    cases=enumerate_cases()
    cnt=rep=eq=band=0
    for us in cases:
        seq=[0,*sorted(us),1]
        maxgap=max(y-x for x,y in zip(seq,seq[1:]))
        delta,tau=params(us)
        eq+=maxgap==delta
        rep+=len(set(us))<len(us)
        band+=delta<=maxgap<delta+tau
        for b,c in [(F(0),F(0)),(F(1,1000),F(1,1000)),(F(1,1300),F(0))]:
            def score(x):
                w,h=x
                return w*h+b*(w+h)+c
            for tagged in [False,True]:
                pp=construct(us,b,c,tagged)
                if tagged: assert len(set(pp))==len(pp)
                ans=cover(pp,score,Q)
                if tagged:
                    if maxgap<delta: assert not ans
                    if maxgap>=delta+tau: assert ans
                else: assert ans==(maxgap>=delta)
                cnt+=1
    print(f"{cnt} exact planar feasibility checks, {len(cases)} input vectors; "
          f"{rep} repeated-input vectors, {eq} exact-gap equalities, {band} transition-band vectors.")
    lift=0
    k=1
    m=8*k-1
    lam=F(1,1000*(k+1))
    for j in (2,3):
        def C(n,r): return comb(n,r) if 0<=r<=n else 0
        base=C(k,j-2)*lam**(j-2)
        b=lam*C(k,j-1)/C(k,j-2)
        c=lam**2*C(k,j)/C(k,j-2)
        def score(x): return sum(prod(ys) for ys in combinations(x,j))
        for us in cases[:32]:
            pp=construct(us,b,c,True)
            grown=[(*x,lam*h/m) for x in pp for h in range(m+1)]
            x=cover(pp,lambda xy: xy[0]*xy[1]+b*(xy[0]+xy[1])+c,Q)
            y=cover(grown,score,base*Q)
            assert x==y
            lift+=1
    print(f"{lift} exact three-dimensional lift comparisons (surface and volume).")

if __name__=="__main__":
    main()
