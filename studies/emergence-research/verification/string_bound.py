"""Sharp single-record probabilities. Build Hermitian matrices and evaluate in
the energy basis, with a common Hamiltonian, positive dates and a simple ground.
"""
from math import sqrt, pi, atan2

import numpy as np


def levels(n):
    assert n >= 2
    c = 1/(2*n)
    h = 1+c
    k = sqrt(1-c*c)
    d = 2*n+2
    e = np.eye(d)
    r = np.zeros((d, d))
    H = np.zeros((d, d), complex)
    H[1:, 1:] = np.eye(d-1)*40*pi
    sigma = np.array([(-1)**j for j in range(n)])
    for j in range(n):
        I = [2*j, 2*j+1+(j == n-1)]
        r[np.ix_(I, I)] = sigma[j]*np.array([[c, k], [k, -c]])
    A = r + np.outer(e[-3], e[-1])+np.outer(e[-1], e[-3])
    B = 2*r-A
    gaps = [1.]
    # Add integral turns on each interval to avoid running the dates to infinity.
    for i in range(1, n):
        S, T = sqrt(i*h**(i+1)), sqrt((1-i*c)*h**i)
        u = -c*S/(k*T)
        b = sqrt(1-u*u)
        w = np.array([u, b, 0.])
        v = np.array([-S/k, b*T, 0.])
        v /= np.linalg.norm(v)
        a, f, z = np.eye(3)
        final = i == n-1
        to = z if final else f
        axis = np.cross(a-w, v-to) if final else z
        axis /= np.linalg.norm(axis)
        x, y, p = axis
        gen = np.array([[0., -p, y], [p, 0., -x], [-y, x, 0.]])

        def angle(q, t):
            return atan2(t @ gen @ q, t @ q-(t @ axis)*(q @ axis))

        angle1 = angle(a, w) + 8*pi
        freq = angle1/gaps[-1]
        ang = angle(v, to)
        gaps.append((ang+2*pi*round((freq-ang)/(2*pi)))/freq)
        sl = slice(2*i-1, 2*i+int(final)+1)
        H[sl, sl] -= 1j*freq*(gen if final else gen[:2, :2])
    H[-2:, -2:] -= 1j*pi/(2*gaps[-1])*np.array([[0., -1.], [1., 0.]])
    assert np.allclose(H, H.T.conj())
    assert np.allclose(A@A, e) and np.allclose(B@B, e)
    assert abs(np.trace(A)) + abs(np.trace(B)) < 1e-13
    energy, U = np.linalg.eigh(H)
    assert energy[0] == 0 and energy[1] > 0
    return energy, U, A, B, gaps, sigma


def check(n, rng):
    energy, U, A, B, gaps, signs = levels(n)
    d = len(U)
    e = np.eye(d)
    a = U.T.conj()@A@U
    b = U.T.conj()@B@U
    g = U.T.conj()[:, 0]
    h = 1+1/(2*n)
    # Work in the rotating frame. Check all the extreme populations.
    x = g
    for j in range(1, n+1):
        assert np.linalg.norm((b-a)@x) < 2e-10
        x = x + signs[j-1]*(a@x)
        y = abs(U@x)**2
        it = 2*j-1+(j == n)
        left = max(0, 2*j-3)
        assert abs(sum(y[it:])-h**j*(1-j/(2*n))) < 1e-9
        assert abs(sum(y[left:it])-j*h**(j+1)) < 1e-9
        x *= np.exp(1j*energy*gaps[j-1])
    delta = np.vdot(x, (a-b)@x).real/2
    assert abs(delta-sqrt(2*n+1)*h**n) < 1e-9, (n, delta)
    # Direct check of the unscaled joint probabilities at absolute dates.
    dates = np.cumsum([0., *gaps])

    def yes(r, t):
        u = np.exp(-1j*energy*t)
        return (e+u[:, None]*r*u.conj())/2
    vals = []
    for r in [a, b]:
        x = g
        for t, o in zip(dates, [*signs, 1], strict=True):
            op = yes(r, t)
            x = (op if o == 1 else e-op) @ x
        vals.append(np.vdot(x, x).real)
    assert abs(4**n*(vals[0]-vals[1])-delta) < 1e-8
    for _ in range(30):
        x, y = g, g
        for t in rng.uniform(-3, 3, 2*n-1):
            x, y = yes(a, t)@x, yes(b, t)@y
            assert abs(np.vdot(g, x-y)) < 1e-10
    return vals[0]-vals[1]


def one():
    g = np.eye(2)[0]
    v = np.array([sqrt(2/3), sqrt(1/3)])
    p = np.outer(v, v)

    def prob(w):
        return np.linalg.norm(p @ (np.exp(1j*np.array([0., w*pi]))*(p@g)))**2
    assert abs(prob(2)-prob(1)-16/27) < 1e-14


if __name__ == "__main__":
    one()
    rng = np.random.default_rng(7493)
    for n in range(2, 15):
        print(n, check(n, rng))
    print("1 qubit pair and 13 equal-H pairs checked, including 390 off-grid schedules.")

