"""Construct the clocks in DERIVATIVES.md and test ambient, internal and moment data."""
from math import pi, sqrt
import numpy as np
from numpy.polynomial.chebyshev import chebvander
from scipy.linalg import null_space
from scipy.optimize import brentq

m = pi/2


def nodes(k, z):
    if z == 0:
        theta = np.arange(1,k+1)*pi/k
    else:
        theta = np.array([brentq(lambda t:k*t+np.arctan(z*np.tan(t/2))-j*pi,
                         (j-.5)*pi/k, j*pi/k, xtol=5e-17, rtol=9e-16) for j in range(1,k+1)])
    y = np.sin(theta/2)**2
    P = (-1.)**np.arange(1,k+1)
    if z > 0:
        P *= np.hypot(1., z*np.tan(theta/2))
    assert max(abs((np.cos(k*theta)-z*np.tan(theta/2)*np.sin(k*theta))/P-1)) < 2e-12
    assert max(abs((np.sin(k*theta)+z*np.tan(theta/2)*np.cos(k*theta))/P)) < 2e-12
    return y,P


def cardinal_slope(y):
    # L'_j(0), computed from gaps to avoid products of tiny quantities.
    t = y[None,:]-y[:,None]
    np.fill_diagonal(t,y)
    values = np.log(y[None,:]) - np.log(np.abs(t))
    return (-1.)**np.arange(len(y))*np.exp(values.sum(axis=1))/y


def project(points, q, k, rhs=0.):
    # Independent polynomial projection in a shifted Chebyshev basis.
    V = chebvander(1-2*points,k)
    D = np.sqrt(q)[:,None]*V
    b = chebvander(1-2*rhs,k).ravel()
    d = np.linalg.lstsq(D.T,b,rcond=None)[0]
    assert np.max(abs(D.T@d-b)) < 2e-10
    return 1/(d@d), d, D


def rounded(B, k, z):
    y,P = nodes(k,z)
    slopes = cardinal_slope(y)
    assert np.isclose(sum(1/y)+sum(-slopes*P),2*k*(k+z),rtol=1e-9)
    if z:
        assert np.isclose(sum(-slopes*y/(1-y)/P),2*k/z,rtol=1e-9)
    odd = 2*np.floor((B*y/pi-1)/2)+1
    assert np.all((B*y-odd*pi>=-1e-8)&(B*y-odd*pi<2*pi+1e-8))
    gaps = np.r_[0.,1.,odd]
    assert np.min(np.diff(gaps)) > 0 and gaps[-1]*pi <= B
    high = odd*pi/B
    s = pi/B
    base = np.prod(1-s/high)
    L = cardinal_slope(high)*s*base/(1-s/high)
    low = base+P@L
    assert low > 0
    assert abs(1-low-(1-base+np.abs(L*P).sum())) < 1e-12
    relative = -low*L/P
    w = .5/(1+sum(relative))
    q = np.r_[.5, w, w*relative]
    e = gaps*pi/B
    poly = np.r_[1.,low,P]
    assert min(q)>0 and max(abs(gaps[1:]%2-1))==0 and abs(q[0]-sum(q[1:]))<1e-14
    lam = q@poly**2
    deficit = w*(1-low**2)+q[2:]@(1-P**2)
    if k<=48:
        opt, _, D = project(e,q,k)
        assert abs(opt-lam)<2e-11
        # The gradient condition for every variation vanishing at 0.
        assert np.max(abs(D.T@(np.sqrt(q)*poly)-lam))<2e-11
    cap = q@(e/(1-e)) if z else None
    assert abs(deficit-w*(1-low+low*(1-base+np.abs(L/P).sum()))) < 1e-12
    if B>16*pi*k*k:
        assert deficit <= m*(4*k*k+2*k*z)/(B-16*pi*k*k)
        if z:
            assert cap <= m*(1+2*k/z)/(B-16*pi*k*k)
    return e,q,deficit,cap


def lift(B, k, beta, p, e, q):
    # Move the lowest level strictly above zero, complete the Riesz vector
    # to a unit one, then check the full positive operator independently.
    for j in range(40):
        shift = pi/2**(j+2)/B
        if e[-1]+shift>=1 or p*(q@(1/(1-e-shift))) >= 1:
            continue
        lam,d0,D = project(e,q,k,-shift)
        if lam>beta:
            break
    else:
        raise AssertionError("insufficient slack")
    d = np.sqrt(q)
    c = sqrt(beta)*d0+sqrt(1-beta/lam)*null_space(D.T)[:,0]
    assert abs(c@c-1)<2e-11
    z = sqrt(p/(1-p))
    L = np.column_stack([np.eye(len(q)),-z*d])
    H = L.T@np.diag(e+shift)@L
    g = np.r_[sqrt(p)*d,sqrt(1-p)]
    f = np.r_[c,0.]
    assert np.linalg.norm(H@g)<2e-12 and abs((g@f)**2-p*beta)<2e-11
    ev = np.linalg.eigvalsh(H)
    assert abs(ev[0])<2e-11 and ev[1]>0 and ev[-1]<1
    v = f
    for j in range(k+1):
        assert max(abs(v-np.r_[c*(e+shift)**j,0.]))<1e-9
        v = H@v
    assert abs(np.exp(-1j*B*(e+shift))@(g[:-1]**2)/p)<1e-8
    return ev[-1]


def check():
    high, joint, direct = 0,0,[]
    for k in [1,2,3,4,6,8,16,24,32,48,64,128,256,512]:
        for a in [250.,2500.,25000.]:
            B = a*k*k
            e,q,loss,_ = rounded(B,k,0)
            assert abs(loss*a/(2*pi)-1)<20/a
            high += 1
        for tau in [.25,.5,1.,2.,4.]:
            z = tau*k
            for a in [1e4,1e5,1e6]:
                B = a*k*k
                e,q,loss,expense = rounded(B,k,z)
                expected_loss = m*(4*k*k+2*k*z)/B
                expected_cost = m*(1+2*k/z)/B
                assert abs(loss/expected_loss-1)<200/a
                assert abs(expense/expected_cost-1)<200/a
                assert (loss+z*z*expense)*(B+20*k*k*(1+2*k/z)**2) >= m*(2*k+z)**2
                # The sum should approach one full unit of budget.
                share = (2*pi*k*k/loss + m/expense)/B
                assert abs(share-1)<200/a
                if k<=16 and a==1e4:
                    beta = 1-expected_loss*(1+200/a)
                    p = 1/(1+expected_cost*(1+200/a))
                    direct.append(lift(B,k,beta,p,e,q))
                joint += 1
    print(f'{high} pure widths, {joint} joint budgets, {len(direct)} full operator lifts.')
    print(f'Largest tested ambient eigenvalue / budget {max(direct):.12g}')
    print('At k=4, beta=.999, p=1/(1+1/32000):')
    k,z = 4,4.
    target = 2*pi*k*k/.001+m*32000
    for ratio in [1,1.001]:
        B = ratio*target
        e,q,loss,expense = rounded(B,k,z)
        print(f'B={B:.6f} deficit={loss:.10g} expense={expense:.10g}')
        if ratio>1:
            top = lift(B,k,.999,1/(1+1/32000),e,q)
            print(f'Full model max energy {B*top:.8f}')


if __name__ == '__main__':
    check()
