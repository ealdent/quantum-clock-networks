"""Seeded tests of the energy-shell constructions and the all-correct objective.
All integrals over rectangular bins below use the exact Fourier coefficients.
Full-matrix checks stay small. The final million-angle sum is only quadrature.
"""
from itertools import product
from math import comb, pi, sin, sqrt, factorial
from functools import reduce
import numpy as np
rng = np.random.default_rng(55212)

def close(x,y):
    np.testing.assert_allclose(x,y,atol=3e-10,rtol=1e-9)

def sine(d):
    return np.sqrt(2/(d+1))*np.sin(pi*np.arange(1,d+1)/(d+1))

def phase_effect(n,a,b):
    k=np.arange(n)[None,:]-np.arange(n)[:,None]
    return np.exp(1j*(a+b)*k/2)*np.sinc(k*(b-a)/(2*pi))*(b-a)/(2*pi)

def shell(d,b,m,L):
    M=(m-1)*(L-1)
    t=np.arange(d)*2*pi/d
    s=sine(d)
    y=sine(L)
    close(np.dot(y[1:],y[:-1]),np.cos(pi/(L+1)))
    # Explicit list of all nonzero amplitudes in the number basis.
    rows=[]; amps=[]
    for q in range(d):
        for js in product(range(L),repeat=m-1):
            row=(d-1-q,)+js+(M+q-sum(js),)
            assert sum(row)==M+d-1 and min(row)>=0
            rows.append(row)
            amps.append(s[q]*np.prod([y[j] for j in js]))
    amps=np.array(amps); rows=np.array(rows)
    close(amps@amps,1)
    assert len(set(map(tuple,rows[:,1:])))==len(rows)
    dims=[L]*(m-1)+[M+d]
    for _ in range(5):
        theta=rng.choice(t); z=rng.uniform(-pi,pi,size=m)
        amp=np.exp(1j*(rows[:,0]*theta+rows[:,1:]@z))@amps
        test=s@np.exp(1j*np.arange(d)*(z[-1]-theta))
        for zi in z[:-1]: test*=y@np.exp(1j*np.arange(L)*(zi-z[-1]))
        close(abs(amp)**2,abs(test)**2)
    # Sum exact all-correct effects, only on nonzero components.
    prob=0.
    for j in range(b):
        a=2*pi*j/b-pi/d
        fx=np.ones((len(amps),len(amps)),complex)
        for ii,n in enumerate(dims,1):
            e=phase_effect(n,a,a+2*pi/b)
            fx*=e[rows[:,ii,None],rows[:,ii]]
        for theta in t[j*(d//b):(j+1)*(d//b)]:
            v=amps*np.exp(1j*rows[:,0]*theta)
            prob+=np.vdot(v,fx@v).real/d
    fail=b/d+b*sin(pi/(2*(d+1)))+b*sqrt(m-1)*sin(pi/(2*(L+1)))
    assert 0<=prob<=1 and 1-prob<=fail+1e-10
    print(f"  d={d}, b={b}, m={m}, L={L}, all correct={prob:.7f}, failure upper={fail:.6f}")

def binomial(N):
    y=np.array([comb(N,j) for j in range(N+1)],float)
    return y/np.linalg.norm(y)

def twirl(d,b,m,N):
    # Input product with given clock profile. Resolve into total-energy sectors.
    y=binomial(N); c=sine(d)
    vec=reduce(np.kron,[c]+[y]*m)
    en=np.array(list(product(range(d),*(range(N+1) for _ in range(m))))).sum(axis=1)
    hits=np.zeros(en.max()+1)
    dims=len(vec)
    for lab in range(b):
        ts=np.arange(lab*d//b,(lab+1)*d//b)*2*pi/d
        z=np.exp(-1j*np.outer(np.arange(d),ts))/sqrt(d)
        a=2*pi*lab/b-pi/d
        ar=phase_effect(N+1,a,a+2*pi/b)
        M=reduce(np.kron,[z@z.conj().T]+[ar]*m)
        assert M.shape==(dims,dims)
        for r in range(len(hits)):
            ix=np.flatnonzero(en==r)
            hits[r]+=np.vdot(vec[ix],M[np.ix_(ix,ix)]@vec[ix]).real
    # Independent evaluation by a finite exact phase design.
    angles=np.arange(len(hits))*2*pi/len(hits)
    ev=0.
    for a in angles:
        v=c*np.exp(-1j*a*np.arange(d))
        f=y*np.exp(-1j*a*np.arange(N+1))
        for j in range(b):
            ts=np.arange(j*d//b,(j+1)*d//b)*2*pi/d
            z=np.exp(-1j*np.outer(np.arange(d),ts))/sqrt(d)
            lo=2*pi*j/b-pi/d
            ev+=np.linalg.norm(z.conj().T@v)**2*np.vdot(f,phase_effect(N+1,lo,lo+2*pi/b)@f).real**m
    close(ev/len(hits),hits.sum())
    probs=hits/np.bincount(en,weights=vec**2)
    assert max(probs)>=hits.sum()-1e-10 and max(probs)<=1+1e-10
    print(f"  d={d}, b={b}, m={m}, N={N}, twirled={hits.sum():.7f}, best sector={max(probs):.7f}")

def test_projection():
    # Direct projection losses on a nonperiodic, noncommuting reader.
    for _ in range(100):
        H=rng.normal(size=6)
        U=np.linalg.qr(rng.normal(size=(6,6))+1j*rng.normal(size=(6,6)))[0]
        p=U[:,:3]@U[:,:3].conj().T
        v=U[:,3]
        y=v.copy()
        cost=0
        for j,s in enumerate(rng.uniform(-7,7,10),1):
            u=np.exp(-1j*s*H)
            z=u.conj()*(p@(u*y))
            cost+=np.linalg.norm(y-z)**2
            y=z
            close(cost,1-np.linalg.norm(y)**2)
            assert abs(np.vdot(v,u*v))**2 <= j*cost+1e-10
    print("1000 projection steps passed for random complex bases and real energy gaps")

def test_sublevel():
    # Interpolate using a maximal-determinant subset (small spectra).
    from itertools import combinations
    for n in range(1,6):
        for _ in range(30):
            e=rng.normal(size=n)*3
            x=rng.uniform(-6,6,2*n)
            rows=np.exp(-1j*np.outer(np.r_[0,x],e))
            ix=max(((0,)+t for t in combinations(range(1,2*n+1),n-1)),
                   key=lambda ind: abs(np.linalg.det(rows[list(ind)])))
            mat=np.linalg.solve(rows[list(ix)].T,rows.T).T
            assert np.all(abs(mat[:,1:])<1+1e-6)
            close(mat@rows[list(ix)],rows)
    print("150 maximal determinant interpolation tests passed")

def main():
    print("Direct stationary coarse clock tests")
    for args in [(6,2,3,3),(8,4,3,4),(10,2,2,12),(20,2,2,25)]: shell(*args)
    print("Product phase average versus sharp energy sectors")
    for args in [(2,2,2,5),(4,2,3,3),(6,3,2,5)]: twirl(*args)
    z=(np.arange(1000000)+.5)*2*pi/1000000
    limit=np.mean((1+abs(np.cos(z)))/2)
    close(limit,.5+1/pi)
    print("Qubit integral",round(limit,10))
    for N in range(1,12):
        for b in [2,3,10]:
            delta=1/(2*(N+1)*(2**N*(N+1)**N/factorial(N))**2)
            assert np.linalg.eigvalsh(phase_effect(N+1,0,2*pi/b))[-1] <= 1-delta+1e-11
    test_projection(); test_sublevel()
if __name__=='__main__': main()
