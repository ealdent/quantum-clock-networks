"""Solve the hidden coupling independently and check a stationary mesh model."""
import math

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import svd


def bend(m):
    assert m <= math.pi
    return m*m/(math.pi+math.sqrt(math.pi**2-m**2))


def rotation(m):
    w = math.sqrt(math.pi**2-m**2)

    def rhs(t, x):
        s = m*np.exp(2j*w*t)
        return np.array([[0,-s.conjugate()],[s,0]])@x

    result = solve_ivp(rhs, (0,1), np.array([1.+0j,0j]), method='DOP853',
                       atol=1e-14,rtol=5e-14,dense_output=True)
    assert result.success
    return result.sol


def closed(m, t):
    w = np.sqrt(np.pi**2-m*m)
    z = np.exp(-1j*w*t)*(np.cos(np.pi*t)+1j*w/np.pi*np.sin(np.pi*t))
    y = np.exp(1j*w*t)*m/np.pi*np.sin(np.pi*t)
    return z,y


def matrix(z, y):
    return np.array([[z,-np.conj(y)],[y,np.conj(z)]])


def phase_tests():
    n = 0
    points = np.linspace(0,1,251)
    for m in np.r_[0.,1e-5,np.linspace(0.1,np.pi,31)]:
        sol = rotation(m)
        z,y = sol(points)
        target = closed(m,points)
        assert np.max(abs(np.array([z,y])-target))<1e-12
        assert max(abs(abs(z)**2+abs(y)**2-1))<1e-12
        assert abs(z[-1]-np.exp(1j*bend(m)))<1e-12
        assert abs(y[-1])<1e-12
        cap = np.sin(np.minimum(m*np.minimum(points,1-points),np.pi/2))
        assert max(abs(y)-cap) < 1e-12
        n += 1
    return n


def stationary(n, strength, stop):
    # Staggered mesh for the two derivatives. The visible coordinate has
    # two atoms. The hidden coordinate has a fixed zero at the left.
    a = 0.3
    s = 0.4
    b = (1-a)/(1+a*np.sinh(s)**2)
    def rho(t):
        R = np.cosh(s*t)-(1-a)*np.tanh(s)*np.sinh(s*t)
        return a*(1-a)*s*np.tanh(s)/R**2
    t = np.linspace(0,1,n+1)
    assert math.sqrt(min(rho(t))/max(rho(t)))>s
    energy = n*rho((t[1:]+t[:-1])/2)
    mu = rho(t)/n
    mu[[0,-1]] /= 2
    mass = np.repeat(mu,2)
    mass[0] += a
    mass[-2] += b
    states = np.array([matrix(*pair) for pair in rotation(strength)(np.minimum(t,stop)).T])
    delta = np.zeros((2*n,2*n+2), dtype=complex)
    for k,v in enumerate(energy):
        u = states[k+1]@states[k].conj().T
        delta[2*k:2*k+2,2*k:2*k+2] = -np.sqrt(v)*u
        delta[2*k:2*k+2,2*k+2:2*k+4] = np.sqrt(v)*np.eye(2)
    active = np.arange(2*n+2)!=1
    Q = delta[:,active]/np.sqrt(mass[active])
    _,freq,V = svd(Q,full_matrices=True)
    column = V[-1,:].conj()
    assert np.linalg.norm(Q@column)<1e-10
    assert freq[-1] > 0.1
    # Recover the normalized histories from the zero singular vector.
    history = np.zeros_like(mass,dtype=complex)
    history[active] = column/np.sqrt(mass[active])
    history /= history[0]
    top, hidden = history[::2],history[1::2]
    assert max(abs(top-states[:,0,0])) < 2e-10
    assert max(abs(hidden-states[:,1,0])) < 2e-10
    atoms = np.array([a,b*abs(top[-1])**2])/np.sum(mass*abs(history)**2)
    return freq, atoms, top[-1]


def stationary_tests():
    trials = 0
    gaps = []
    for n in (24,48,96):
        base,atoms,_ = stationary(n,0.,1.)
        gaps.append(abs(base[-1]-.4))
        for m in (0.5,2.25,np.pi):
            freq,p,q = stationary(n,m,1.)
            assert max(abs(freq-base)) < 1e-10
            assert max(abs(p-atoms)) < 1e-11
            assert abs(q-np.exp(1j*bend(m))) < 2e-10
            _,cut,_ = stationary(n,m,0.5)
            assert cut[0]>atoms[0] and cut[1]<atoms[1]
            trials += 1
    assert gaps[-1] < 3e-7
    assert all(3.99 < x/y < 4.01 for x,y in zip(gaps,gaps[1:]))
    return trials


if __name__ == "__main__":
    print(f"PASS {phase_tests()} independent two-channel integrations including full reversal")
    print(f"PASS {stationary_tests()} mesh pairs, full spectra and end weights match, midpoint test rejects")
