"""Independent finite tests for the endpoint, the logarithmic weights and the joint examples."""
from math import (log,exp,expm1,sqrt,sin,cos,pi,fsum,isclose)
from cmath import exp as cexp
from math import prod
from fractions import Fraction as Q
import json

if not __debug__:
    raise SystemExit("Run Python with assertions enabled.")

def disk():
    # Compare moving-node residues to the actual contour quadrature.
    worst=worst_mod=0
    count=0
    for xi in (-1.5,-.35,.7,1.9):
        ls=(.047,.082,.123,.16)
        nodes=[l*(1+1j*xi) for l in ls]
        def F(z,v):
            al=2*v-1
            return (2*z-1-al)/(1-al.conjugate()*(2*z-1))
        def B(z):
            return prod(F(z,v) for v in nodes)
        b=.62
        assert abs(B(b))**2<=exp(-(1-(2*b-1)**2)*sum(ls)/2)
        n=4096
        circle=[]
        for i in range(n):
            s=.5*cexp(2j*pi*(i+.5)/n)
            w=.5+s
            worst_mod=max(worst_mod,abs(abs(B(w))-1))
            circle.append((w,s*w**8*B(b)/((w-b)*B(w)*n)))
        for la in [-3.1,-.01,2.,9.2]:
            integral=sum(q*cexp((2-w+2j*xi)*la) for w,q in circle)
            target=b**8*cexp((2-b+2j*xi)*la)
            for l,w in zip(ls,nodes):
                derivative=2/(1-abs(2*w-1)**2)*prod(F(w,v) for v in nodes if v!=w)
                target+=w**8*cexp((2-l)*(1+1j*xi)*la)*B(b)/((w-b)*derivative)
            worst=max(worst,abs(integral-target)/(1+abs(target)))
            count+=1
    assert worst<2e-11 and worst_mod<2e-13
    # Compare the same two node sequences using the exact product at disk center.
    q=[]
    for power in (1,2):
        def magnitude(n):
            return exp(fsum(log(abs(2*(1+.8j)/j**power-1)) for j in range(5,n+1)))
        q.append([magnitude(n) for n in (100,10000)])
    assert q[0][1]/q[0][0]<.0002 and q[1][1]/q[1][0]>.97
    return dict(cases=count,max_scaled_residue_error=worst,max_unit_circle_error=worst_mod,
                disk_products_at_100_and_10000=q)

def obstruction():
    # Finite polynomial version on geometric marks 2^k. Check both Jordan laws exactly.
    roots=[Q(1,4),Q(1,1),Q(1,1),Q(2,3),Q(3,4),Q(4,5),Q(6,7),Q(7,8)]
    coeff=[Q(1)]
    for r in roots:
        coeff=[x-r*y for x,y in zip([Q(0)]+coeff,coeff+[Q(0)])]
    assert all(sum(c*r**k for k,c in enumerate(coeff))==0 for r in roots)
    laws=[[max(Q(0),s*c)/4**k for k,c in enumerate(coeff)] for s in (-1,1)]
    assert sum(laws[0])==sum(laws[1])>0
    laws=[[x/sum(law) for x in law] for law in laws]
    assert all(x*y==0 for x,y in zip(*laws))
    for r in roots:
        moments=[sum(a*(4*r)**j for j,a in enumerate(law)) for law in laws]
        assert moments[0]==moments[1]
    return dict(degree=len(coeff)-1,tested_exponents=len(set(roots))-2,
                matched_second_moment=str(moments[0]),support_union=[2**i for i in range(len(coeff))])

def bridge():
    # Integrate the phase-shifted count and compare the ordinary law at four phases.
    T=log(4)
    freq=2*pi/T
    def u(x): return cos(freq*x)/8
    n=16000
    step=32/n
    freqs=[]
    rescaled=[]
    for phase in [0,T/4,T/2,3*T/4]:
        def cell(i):
            v=-(i+.5)*step
            q1=.25+u(phase+v)
            q2=.0625-u(phase+v+T)/4
            return step*exp(v)*q1,step*exp(v)*(q1+4*q2)
        vals=[cell(i) for i in range(n)]
        f,d=map(fsum,zip(*vals))
        assert abs(f-(.25+(cexp(1j*freq*phase)/(1+1j*freq)).real/8))<1e-6
        freqs.append(f)
        rescaled.append(d)
    assert max(freqs)-min(freqs)>.05 and max(abs(x-.5) for x in rescaled)<1e-7
    return dict(ordinary_frequencies=freqs,rescaled_counts=rescaled)

def characters():
    # Product Haar SU(2) quadrature. Compute Q directly from trigonometric traces.
    angles=[(pi*j/48,2*sin(pi*j/48)**2/48) for j in range(1,48)]
    def ch(j,x):return sin((1+j)*x)/sin(x)
    def integral(f):
        return fsum(w*v*f(a,b)**2 for a,w in angles for b,v in angles)
    examples=[]
    for j,k in ((1,1),(2,3),(4,7),(9,9)):
        m=integral(lambda x,y:ch(j,x)**2*ch(k,y)**2)
        assert abs(m-(j+1)*(k+1))<2e-10
        examples.append(m)
    joint=integral(lambda x,y:ch(1,x)**2+ch(1,y)**2)
    assert abs(joint-6)<1e-11
    return dict(product_examples=examples,sum_of_two_squares=joint)

def slow():
    # In a continuous prime-density model use v=log w. The factor dw/w becomes dv.
    errors=[]
    for R in [12,30,70,160]:
        ell=exp(R)
        logP=ell+R-log(R)-log(2)
        n=24000
        step=(R+40)/n
        def term(i):
            w=exp((i+.5)*step)
            return step*ell/(logP+w)/log(logP+w)
        excess=fsum(term(i) for i in range(n))
        # Unit coefficient perturbation 1/log log p changes the leading term by sqrt(2)/2.
        change=sqrt(2)*excess/(sqrt(1+excess/R)+1)
        errors.append(abs(change-sqrt(2)/2))
    assert all(x>y for x,y in zip(errors,errors[1:])) and errors[-1]<.002
    return dict(R=[12,30,70,160],boundary_shift_abs_errors=errors)

def prime_windows():
    # Build actual prime windows. Verify both vanishing moments and the Taylor bound.
    limit=1202604
    sieve=bytearray(b'\x01')*(limit+1)
    sieve[:2]=b'\x00\x00'
    for d in range(2,int(sqrt(limit))+1):
        if sieve[d]:
            sieve[d*d::d]=b'\x00'*((limit-d*d)//d+1)
    primes=[p for p in range(limit+1) if sieve[p]]
    def phi(v):
        if v>=1: return v-log(2)
        lo,hi=0.,70.
        for _ in range(45):
            x=(lo+hi)/2
            if 2*x/(exp(x)-exp(-x))>v: lo=x
            else: hi=x
        t=exp(-x)
        return 2*v*t/(1+t*t)-log(1+t*t)-2*x*t*t/(1+t*t)
    ratios=[]
    worst_affine=0.
    cuts=[]
    for s in (.56,.71,.9):
        for n in (6,8,10,12,13):
            h=(exp(-(1-s)*n)*n)**(1/3)
            groups=int(1/h)+1
            buckets=[[] for _ in range(groups)]
            for p in primes:
                v=log(p)-n
                if 0<=v<1:
                    buckets[int(v*groups)].append(exp(-s*v))
            vals=max(buckets,key=len)
            m=len(vals)//3
            # At most 900 sites suffice for the finite check.
            m=min(m,300)
            vals=[vals[int(i*len(vals)/(3*m))] for i in range(3*m)]
            x,y,z=[fsum(vals[i*m:(i+1)*m])/m for i in range(3)]
            c=(y-z)/(x-z)
            weights=[c]*m+[-1.]*m+[1-c]*m
            assert 0<c<1 and max(c,1-c)*m>=m/2
            assert abs(fsum(weights))<1e-10
            assert abs(fsum(a*b for a,b in zip(weights,vals)))<1e-10
            cuts.append(round(max(c,1-c),6))
            for scale in (.35,.8,1.,1.25,1.8,4.):
                obj=abs(fsum(a*phi(scale*v) for a,v in zip(weights,vals)))
                bound=1.5*scale**2*fsum(abs(a)*(v-y)**2 for a,v in zip(weights,vals))
                assert obj<=bound+1e-10
                ratios.append(obj/bound)
                if scale*min(vals)>=1:
                    worst_affine=max(worst_affine,obj)
    assert worst_affine<1e-10
    return dict(prime_count=len(primes),windows=len(cuts),tests=len(ratios),
                max_taylor_ratio=max(ratios),max_affine_residual=worst_affine,
                minimum_relative_cut=min(cuts))

def spectral():
    # Directly maximize test samples of the exact one-prime log quotient.
    from math import log1p
    n=0
    worst=0.
    for y in (.003,.01,.03,.1,.2):
        for t in (2*y,3*y,.7,1.):
            for i in range(500):
                u=(i+1)/1000
                a=2*sqrt(u*(1-u))
                entropy=-u*log(u)-(1-u)*log(1-u)
                norm2log=(1+y)*log(u**(1/(1+y))+(1-u)**(1/(1+y)))
                exact=log1p(t*a)-norm2log
                upper=log1p(t)-y*log(2)
                assert norm2log>=y*entropy-1e-14
                assert exact<=upper+1e-14
                if i==499: assert abs(exact-upper)<1e-14
                worst=max(worst,exact-upper)
                n+=1
    # Compare the centered exponent to the quadratic estimate in the product truncation.
    m=0
    for v in [.001,.03,.15,.4,.7,.98,1.,2.]:
        if v>=1: u=.5
        else:
            lo,hi=0.,40.
            for _ in range(65):
                x=(lo+hi)/2
                if 2*x/(exp(x)-exp(-x))>v: lo=x
                else: hi=x
            u=1/(1+exp(2*x))
        for y in [.0001,.01,.15]:
            t=v*y
            a=t*sqrt(u*(1-u))
            q=(u+a)/(1+2*a)
            l,r=-log(u),-log(1-u)
            for z in [.003,.01,.025]:
                left=log(q*exp(z*l)+(1-q)*exp(z*r))-z*(q*l+(1-q)*r)
                right=.5*z*z*(q*l*l*exp(z*l)+(1-q)*r*r*exp(z*r))
                assert -1e-14<=left<=right+1e-14
                m+=1
    return dict(local_tests=n,tilt_tests=m,max_excess=worst)

print(json.dumps(dict(moving_nodes=disk(),signed_laws=obstruction(),
                      oscillating_law=bridge(),joint_moments=characters(),slow_rate=slow(),
                      prime_windows=prime_windows(),spectral=spectral()),indent=2))
