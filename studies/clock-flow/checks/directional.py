"""Compare signed stationary transfers with their independent mode sums."""
import math

import numpy as np
from scipy.integrate import quad
from scipy.linalg import eigh


def directed_modes():
    # Half-width is the unit of length. c shifts the input detector.
    j = np.arange(80000)
    runs = 0
    for s, a in ((0.3, 0.12), (1, 0.5), (2.1, 0.7)):
        b = (1-a)/(1+a*np.sinh(s)**2)
        energy = np.hypot(s, np.pi*j)
        weight = -a*b*s*np.sinh(s)*(-1.)**j/energy**2
        weight[1:] *= 2
        for c in (-1, -0.54, 0, 0.38, 1):
            # The directed overlap vanishes throughout [-1+c,1+c].
            for t in np.linspace(c-1, c+1, 13):
                overlap = a*b + weight @ np.cos((t-c)*energy)
                assert abs(overlap) < 4e-6
            for lam in (0.19, 0.84, 2.9, 9):
                w = math.hypot(lam, s)
                base = a*b*s*np.sinh(s)/(lam*w*np.sinh(w))
                for sign in (-1, 1):
                    # Independent resolvent sum over both signs of every energy.
                    x = 1j*sign*energy
                    got = a*b/lam + weight @ (np.exp(1j*c*energy)/(lam+x)).real
                    expected = np.exp(-sign*lam*c)*base
                    assert abs(got-expected) < 4e-12
                    runs += 1
            # Logarithmic slope at large offsets, evaluated without underflow.
            def logtransfer(lam, sign):
                w = np.hypot(lam, s)
                return (np.log(a*b*s*np.sinh(s)) - np.log(lam*w)
                        - (w - np.log(2) + np.log1p(-np.exp(-2*w))) - sign*c*lam)
            for sign in (-1,1):
                length = (logtransfer(1e6, sign)-logtransfer(2e6, sign))/1e6
                assert abs(length-(1+sign*c)) < 2e-6
    return runs


def ring():
    # Unit circle, D=-i d/dx. Detector arcs [0,.25], [.75,1].
    for lam in (0.5, 2, 11):
        for s in (-1, 1):
            def transfer(t):
                return max(0, 0.25-abs((s*t) % 1 - 0.75))*np.exp(-lam*t)
            val = quad(transfer, 0, 1, points=[0.25,0.5,0.75])[0]/(-np.expm1(-lam))
            length = 0.5 if s==1 else 0
            assert abs(val-np.exp(-lam*length)*np.expm1(-lam/4)**2/
                       (lam**2*(-np.expm1(-lam)))) < 2e-15
    assert math.cosh(math.pi) > 3 > math.cosh(math.pi/2)


def imitate():
    # Keep both signs. A single inverse compression mixing signs need
    # not be invertible, even on a one-dimensional subspace.
    rng = np.random.default_rng(4512)
    e = np.r_[0., -np.geomspace(1, 95, 125), np.geomspace(1.3, 60, 153)]
    n = len(e)
    def resolvent(v, z):
        return v/(e[:,None]-z)
    vectors = [np.linalg.qr(rng.normal(size=(n,2))+1j*rng.normal(size=(n,2)))[0]]
    tests = []
    for z in (0.45j, -1j, 4j, -13j, 0.8-2j, -4+1j):
        x = vectors[0] if len(tests) % 3 != 2 else vectors[-1]
        y = resolvent(x,z)
        tests.append((x,y,z))
        vectors.append(y)
    v = np.column_stack(vectors)
    basis = [np.eye(n,1)]
    eigenvalues = [0.]
    for sign in (1,-1):
        idx = sign*e > 0
        u,h,_ = np.linalg.svd(v[idx],full_matrices=False)
        u = u[:,h>1e-13]
        T = u.conj().T @ (u/e[idx,None])
        data,rot = eigh(T)
        assert min(sign*data)>0
        chosen = np.zeros((n,len(data)),complex)
        chosen[idx] = u@rot
        basis.append(chosen)
        eigenvalues.extend(1/data)
    U = np.column_stack(basis)
    d = np.array(eigenvalues)
    assert min(abs(d[1:])) >= 1-1e-12
    assert np.linalg.norm(U.conj().T@U-np.eye(len(d))) < 5e-13
    assert np.linalg.norm(U@(U.conj().T@v)-v) < 2e-12
    for x,y,z in tests:
        assert np.linalg.norm(U@((U.conj().T@x)/(d[:,None]-z))-y)<1e-11
    x = vectors[0]
    assert np.linalg.norm(U@((U.conj().T@x)/(d[:,None]-17j))-resolvent(x,17j))>1e-6
    return n,len(d)


if __name__=="__main__":
    print(f"PASS {directed_modes()} signed transfers with shifted detectors, including one-way limits")
    ring()
    print("PASS the ring violates the one-sided full-length inference, satisfies the average bound")
    n,k = imitate()
    print(f"PASS signed inverse compression {n} to {k} levels, 6 probes, a withheld disagreement")
