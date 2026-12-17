"""Finite tests of the triangle proofs and entanglement concentration."""
import itertools, math
import numpy as np
from numpy.testing import assert_allclose

def pure_triangle(m):
    """Exact up to floating-point evaluation, using two independent total coordinates.
    n0, n1, n2 independent binomial(m,1/2), totals reduced to n0-n2 and n1-n0.
    At fixed n0 each remaining variable can be distributed by an outer product.
    The edge of interest shifts only one of those coordinates."""
    b = np.array([math.comb(m,i)/2**m for i in range(m+1)])
    P = np.zeros((2*m+1,2*m+1))
    for i in range(m+1):
        P[i:i+m+1,m-i:2*m-i+1] += b[i]*np.outer(b[::-1],b)
    assert_allclose(P.sum(),1.)
    return np.sqrt(b[:-1]*b[1:]).sum(), np.sqrt(P[:-1,:]*P[1:,:]).sum()

def triangle():
    direct, M = pure_triangle(1)
    assert_allclose([direct,M],[.5,(1+np.sqrt(2))/4])
    upper=M-(np.sqrt(4.41+6*(2-np.sqrt(2)))-2.1)**2/432
    S = np.linspace(-np.pi,np.pi,501)
    q = np.linspace(0,2*np.pi,11,endpoint=False)
    a,b=np.meshgrid(q,q)
    x = np.array([np.broadcast_to(a[...,None],a.shape+(len(S),)),
        np.broadcast_to(b[...,None],b.shape+(len(S),)),S-a[...,None]-b[...,None]])
    prob=np.prod(1+np.cos(x),axis=0)
    mom=(np.exp(1j*x)*prob).mean(axis=(1,2))
    assert_allclose(prob.mean(axis=(0,1)),1+np.cos(S)/4)
    for val in mom: assert_allclose(val,.5+np.exp(1j*S)/4)
    G=(mom[0]*np.exp(-1j*S/3)).real
    lo=G[len(S)//4]
    assert_allclose(lo,np.sqrt(3)/4+1/8)
    if np.max(G-lo-np.cos(S)/(6*(np.sqrt(3)-1)))>1e-12: raise AssertionError("tangent")
    print(f"Triangle: consistent lower {lo:.10f}, flagged lower {np.sqrt(5)/4:.10f}, "
          f"Section 5 upper {upper:.10f}, individual ceiling {M:.10f}")
    print("m   direct M    triangle M   m*(1-triangle M)")
    for m in (1,2,4,8,16,32,64,128):
        d,t=pure_triangle(m)
        if d > t + 1e-12 or t > 1 + 1e-12:
            raise AssertionError("mode bound")
        print(f"{m:3d} {d:.9f} {t:.9f} {m*(1-t):.9f}")

def concentration():
    # Greedy convex decomposition of capped probability vectors, sampling
    # subsets with a cyclic systematic sampler. Nonuniform sector weights.
    m=5
    p=np.array([.28,.49,.23])
    possible=np.array(list(itertools.product(range(3),repeat=m)))
    probs=p[possible].prod(axis=1)
    for t in (3,4,5):
        lam=probs[possible.sum(axis=1)==t]
        lam/=lam.sum()
        K=4
        assert lam.max()<1/K
        ends=np.cumsum(K*lam)
        cuts=np.unique(np.r_[0.,ends%1,1.])
        completeness=np.zeros_like(lam)
        for a,b in zip(cuts[:-1],cuts[1:]):
            if b-a<1e-14: continue
            chosen=np.searchsorted(ends,(a+b)/2+np.arange(K))
            assert len(set(chosen))==K
            coeff=np.sqrt((b-a)/(K*lam[chosen]))
            assert_allclose(np.sqrt(lam[chosen])*coeff,np.sqrt((b-a)/K))
            completeness[chosen]+=coeff**2
        assert_allclose(completeness,1.,atol=1.e-11)
    print('Capped Schmidt conversion, 3 nonuniform qutrit sectors passed')


if __name__ == "__main__":
    triangle()
    concentration()
