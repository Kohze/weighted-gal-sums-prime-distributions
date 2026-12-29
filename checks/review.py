"""Cross-check the new estimates with independent finite computations."""
from math import exp, sin, log, log1p, sqrt, fsum, prod
from random import Random
import json
if not __debug__: raise SystemExit("Assertions required")

def oriented():
    # Kernel satisfying the envelope with an elementary primitive.
    # This function is a control for the integral identity, not the variational kernel.
    def k(v): return 2/(1+abs(v))
    def primitive(v): return (2 if v>=0 else -2)*log1p(abs(v))
    random=Random(62027)
    n=0
    worst=0.
    for M in [2,3,7,30,50]:
        for w in [-5*M,-1,0.,.5,M/2,M,M+.2,2*M,4*M]:
            d=1+min(abs(w),abs(w-M))
            for shift in [-2*M,-.5*d,0.,.5*d,random.uniform(-1,1)*d/2,2*M]:
                left=primitive(w-M)-primitive(w-M-shift)
                right=primitive(w)-primitive(w-shift)
                b=left-right
                if 2*abs(shift)<=d:
                    assert abs(b)<=8*abs(shift)/d+1e-11
                # Independently integrate by composite Simpson, splitting at both cusps.
                grid=sorted(set([w-M,w]+[v for v in [0.,shift] if w-M<v<w]))
                def f(v): return k(v-shift)-k(v)
                vals=[]
                for l,r in zip(grid,grid[1:]):
                    h=(r-l)/4096
                    vals.append(h*fsum((1 if j in (0,4096) else 4 if j%2 else 2)*
                                          f(l+h*j) for j in range(4097))/3)
                err=abs(fsum(vals)-b)
                worst=max(worst,err)
                n+=1
    assert worst<1e-7
    return dict(cases=n,largest_absolute_error=worst)

def sharp():
    # Compute only the leading reciprocal tail 2*indicator(v>=1)/v.
    # The discarded integrable remainder changes the integrated result by O(1).
    D=log(4)
    def primitive2(v): return 2*(v*log(v)-v+1) if v>=1 else 0
    rows=[]
    for M in [10,100,1000,10000,100000,1000000]:
        exact=primitive2(M)-primitive2(M-D)
        main=2*D*log(M)
        assert 0<main-exact<2*D*D/M
        rows.append([M,exact/log(M)])
    assert abs(rows[-1][1]-2*D)<1e-6
    return dict(target=2*D,reciprocal_tail=rows)

def order():
    rng=Random(28)
    def loss(x): return x-1-log(x)
    worst=0.
    for _ in range(10000):
        d,t=exp(rng.uniform(-6,6)),exp(rng.uniform(-6,6))
        diff=d*(t-1)-log(t)+loss(d)
        err=abs(diff-loss(d*t))/(1+abs(diff))
        worst=max(err,worst)
        assert loss(d)+1e-12>=(sqrt(d)-1)**2 and diff>=-1e-12
        assert abs(d*(1/d-1)+log(d)+loss(d))<1e-12
    assert worst<1e-12
    return dict(cases=10000,scaled_error=worst)

def tensor():
    # Choose t >= 2y. The exact local operator norm then has the uniform test.
    rng=Random(7714)
    n=0
    top=0
    for m in range(1,7):
        for y in [.01,.1,.25,.45]:
            for test in range(8):
                t=[rng.uniform(2*y,1) for _ in range(m)]
                M=prod((1+a)*2**(-y) for a in t)
                S=rng.sample(range(2**m),rng.randint(1,2**m)) if test else list(range(2**m))
                f=[rng.uniform(.1,2) if test else 1. for _ in S]
                Z=fsum(x*x for x in f)
                E=fsum(f[i]*f[j]*prod(x for k,x in enumerate(t) if (a^b)>>k&1)
                       for i,a in enumerate(S) for j,b in enumerate(S))/Z
                ratio=E/(M*len(S)**y)
                assert ratio<=1+1e-12
                if test: top=max(top,ratio)
                else: assert abs(1-ratio)<1e-12
                n+=1
    return dict(cases=n,full_cube_equalities=24,max_random_ratio=top)
print(json.dumps(dict(boundary=oriented(),reciprocal=sharp(),profile=order(),support=tensor()),indent=2))
