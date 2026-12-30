"""Independent finite Hermitian-matrix checks for NEXT.
Solve the two norm problems, extract a small arc model from truncated moments
and synthesize a common projective readout and a common curvature model.
"""
from math import pi

import numpy as np
from scipy.linalg import block_diag, expm, null_space, orth
from scipy.optimize import brentq

rng = np.random.default_rng(20110623)
star = lambda x: x.conj().T
eye = lambda n: np.eye(n, dtype=complex)
noise = lambda n, m: rng.normal(size=(n, m))+1j*rng.normal(size=(n, m))
norm2 = lambda x: np.vdot(x, x).real
quad = lambda A, x: np.vdot(x, A@x).real


def close(a, b, tol=3e-8):
    assert np.max(np.abs(a-b), initial=0.) <= tol, np.max(np.abs(a-b))


def psd(a):
    close(a, star(a))
    assert np.linalg.eigvalsh(a)[0] >= -1e-8


def root(a):
    psd(a)
    e, U = np.linalg.eigh(a)
    return (U*np.sqrt(e.clip(0)))@star(U)


def dilation(a):
    B = root(a-a@a)
    P = np.block([[a, B], [B, eye(len(a))-a]])
    close(P@P, P)
    return P


def random_h(n, b=1.):
    U = np.linalg.qr(noise(n, n))[0]
    return (U*rng.uniform(-b, b, n))@star(U)


def extend(column, b=1.):
    """Complete prescribed action on the first d axes, norm at most b."""
    n, d = column.shape
    A, B = column[:d]/b, column[d:]/b
    close(A, star(A))
    F = B@np.linalg.pinv(root(eye(d)-A@A), rcond=1e-8)
    H = b*np.block([[A, star(B)], [B, -F@A@star(F)]])
    close(H, star(H))
    close(H[:, :d], column)
    psd(b**2*eye(n)-H@H)
    return H


class Calibration:
    """g=e0, calibrated first level, and a nontrivial rank-d defect."""
    def __init__(self, d):
        self.d = d
        n = d+2
        p = .39
        g = eye(n)[:, 0]
        f = np.ones(d+1)/np.sqrt(d+1)
        orthog = block_diag(eye(1), np.column_stack((f, null_space(f[None]))))
        u = np.sqrt(p)*g+np.sqrt(1-p)*orthog[:, 1]
        self.a = rng.uniform(.08, .92, d)
        self.J = orthog[:, 2:]
        self.A = np.outer(u, u.conj())+(self.J*self.a)@star(self.J)
        self.B = self.J*np.sqrt(self.a*(1-self.a))
        self.g = g
        self.H = np.diag([0., *np.sort(rng.uniform(.1, 4., d+1))])

    def xy(self, t, sign):
        v = expm(-1j*t*self.H)@self.A@self.g
        return (self.A@v if sign else v-self.A@v), (2*sign-1)*star(self.B)@v

    def seed(self, Q):
        G = np.diag(1-self.a)
        P = block_diag(np.block([[self.A, self.B], [star(self.B), G]]), Q)
        close(P, star(P))
        close(P@P, P)
        return P

    def direct(self, H, Q, t, sign, lag, answer=True):
        """Apply all three projections from scratch."""
        G = block_diag(self.H, H)
        P = self.seed(Q)
        g = eye(len(G))[:, 0]
        W = expm(1j*lag*G)
        v = expm(-1j*t*G)@P@g
        x = P@v if sign else v-P@v
        z = W@x
        return norm2(P@z if answer else z-P@z)


def solve(C, X, y, yes):
    """Analytic trust-region optimum and independent dual evaluation."""
    a = C.a if yes else 1-C.a
    A = C.A if yes else eye(len(X))-C.A
    s = 1 if yes else -1
    b = s*star(C.B)@X
    r = norm2(y)

    def point(l):
        return -b/(1-a+l)

    lam = 0.
    if norm2(point(0)) > r:
        lam = brentq(lambda l: norm2(point(l))-r, 0, 1e6, xtol=1e-14)
    z = point(lam)
    direct = quad(A, X)+2*np.vdot(b, z).real+quad(np.diag(1-a), z)
    dual = quad(A, X)-lam*r-np.sum(abs(b)**2/(1-a+lam))
    close(direct, dual)
    return z, direct


def send(y, z, lag, center):
    """Exhibit a band Hamiltonian with the required hidden image."""
    r = np.linalg.norm(y)
    e = np.r_[y, 0.]/r
    f = np.r_[z, np.sqrt(max(0., r*r-norm2(z)))]/r*np.exp(-1j*lag*center)
    a = np.vdot(e, f)
    d = np.linalg.norm(f-a*e)
    if d < 1e-8:
        close(a*e, f)
        return (center+np.angle(a)/lag)*eye(len(e))
    B = np.column_stack((e, (f-a*e)/d))
    theta = np.arccos(a.real)
    U = np.array([[a, -d], [d, a.conj()]])
    K = B@(U-star(U))@star(B)*theta/(2j*lag*np.sin(theta))
    H = center*eye(len(e))+K
    close(H, star(H))
    close(expm(1j*lag*H)@e, np.exp(1j*lag*center)*f)
    close(np.linalg.norm(K, 2), theta/abs(lag))
    return H


def one(C):
    center = 9.
    lag = rng.uniform(.5, 2.)
    t = rng.uniform(.2, 4.)
    x, y = C.xy(t, True)
    X = expm(1j*lag*C.H)@x
    for yes in (True, False):
        z, val = solve(C, X, y, yes)
        H = send(y, z, lag, center)
        assert np.linalg.eigvalsh(H)[0] > 0
        Q = (1-int(yes))*eye(1)
        close(C.direct(H, Q, t, True, lag, yes), val)
        for _ in range(4):
            h = center*eye(C.d+1)+random_h(C.d+1, .7)
            value = C.direct(h, Q, t, True, lag, yes)
            assert value >= val-1e-9
            Y = expm(1j*lag*h)@np.r_[y, 0.]
            Z = Y[:-1]
            assert np.vdot(np.exp(1j*center*lag)*y, Z).real >= norm2(y)*np.cos(lag*.7)-1e-10
            close(C.direct(send(y, Z, lag, center), Q, t, True, lag, yes), value)


def arc_from_gram(G, M, d, alpha):
    """Remove the starting Hamiltonian. Recover a small one from G alone."""
    vals, U = np.linalg.eigh(G)
    pick = vals > 1e-11
    V = np.sqrt(vals[pick, None])*star(U[:, pick])
    close(star(V)@V, G)
    W = V[:, :d]
    V = star(np.hstack((W, null_space(star(W)))))@V
    C = (V[:, d:]+V[:, :-d])/2
    D = (V[:, d:]-V[:, :-d])/(2j)
    b = np.tan(alpha/2)
    psd(b*b*star(C)@C-star(D)@D)
    dom = orth(C)
    F = np.column_stack((dom, null_space(star(dom))))
    T = F@extend(star(F)@D@np.linalg.pinv(C)@dom, b)@star(F)
    close(T@C, D)
    E, S = np.linalg.eigh(T)
    h = (S*(2*np.arctan(E)))@star(S)
    assert max(abs(np.linalg.eigvalsh(h))) <= alpha+1e-10
    for j in range(M+1):
        close(expm(1j*j*h)[:, :d], V[:, d*j:d*(j+1)])
    return h


def grid(C):
    m, d = 4, C.d
    n = (m+3)*d
    b = 2.7
    c = 5.
    lags = np.arange(-2, 3)
    G0 = random_h(n, b)
    # Centered moments. Start with a large hidden device.
    L = {k: expm(1j*k*G0)[:d, :d] for k in range(-m, m+1)}
    G = np.block([[L[j-i] for j in lags] for i in lags])
    localizer = np.block([[(L[j-i+1]+L[j-i-1])/2-np.cos(b)*L[j-i]
                            for j in range(m)] for i in range(m)])
    psd(G)
    psd(localizer)
    reduced = arc_from_gram(G, m, d, b)
    r = len(reduced)
    h = reduced+c*eye(r)
    H = G0+c*eye(n)
    Y = np.hstack([expm(1j*j*H)[:, :d] for j in lags])
    V = np.hstack([expm(1j*j*h)[:, :d] for j in lags])
    Z = V[:d]
    close(Z, Y[:d])
    close(star(Y)@Y, star(V)@V)
    # Build W from an independent high-dimensional projector, then discard it.
    M = orth(noise(n-d, (n-d)//2))
    Q = M@star(M)
    W = star(Y)@block_diag(np.diag(1-C.a), Q)@Y
    slack = W-star(Z)@np.diag(1-C.a)@Z
    psd(slack)
    psd(star(V)@V-W-star(Z)@np.diag(C.a)@Z)
    P = np.linalg.pinv(V[d:])
    R = star(P)@slack@P
    close(star(V[d:])@R@V[d:], slack)
    psd(R)
    psd(eye(r-d)-R)
    Q2 = dilation((R+star(R))/2)
    H2 = block_diag(h, c*eye(r-d))
    assert len(H2) <= (2*m+1)*d
    for idx, j in enumerate(lags):
        sl = slice(d*idx, d*(idx+1))
        for sign in (False, True):
            t = rng.uniform(.5, 2.)
            x, y = C.xy(t, sign)
            X = expm(1j*j*C.H)@x
            p = quad(C.A, X)+2*np.vdot(star(C.B)@X, Z[:, sl]@y).real+quad(W[sl, sl], y)
            close(C.direct(H, Q, t, sign, j), p)
            close(C.direct(H2, Q2, t, sign, j), p)


def curvature(C):
    """Recover a common generator from the two slack operators in (12)."""
    d = C.d
    K = random_h(d, .6)
    c = 2.
    b = 1.
    D = root(b*b*eye(d)-K@K)
    e = .4*random_h(d)+.5*eye(d)
    Sm, Sp = D@e@D, D@(eye(d)-e)@D*.7
    T = extend(np.vstack((K, root(Sm), root(Sp))), b)
    H = c*eye(3*d)+T
    Q = block_diag(0*eye(d), eye(d))
    for sign in [True, False]:
        t = rng.uniform(.2, 4.)
        x, y = C.xy(t, sign)
        VA = eye(len(C.A))-C.A if sign else C.A
        a = root(VA)@(C.H-c*eye(len(C.H)))@x
        R = C.a if sign else 1-C.a
        W = K@np.diag(R)@K+(Sm if sign else Sp)
        val = norm2(a)+2*(1-2*sign)*np.vdot(a, C.J@(np.sqrt(R)*(K@y))).real+quad(W, y)
        step = 1e-4
        measured = sum(C.direct(H, Q, t, sign, lag, not sign)
                       for lag in [step, -step])/(2*step**2)
        close(val, measured, 1e-7)
        # Same calibration and generator, two readings at the width floor.
        T0 = np.block([[0*eye(d), b*eye(d)], [b*eye(d), 0*eye(d)]])
        probs = [C.direct(c*eye(2*d)+T0, u*eye(d), t, sign, .3) for u in [0, 1]]
        close(probs[1]-probs[0], np.sin(.3*b)**2*norm2(y))


def exact_floor():
    """Verify the sharp example with an explicit coherent component."""
    e = eye(5)
    g = e[0]
    a = (e[1]+e[2])/np.sqrt(2)
    d = (e[1]-e[2])/np.sqrt(2)
    v = (g+a)/np.sqrt(2)
    w = (d+e[3])/np.sqrt(2)
    Y = np.outer(v, v)+np.outer(w, w)
    for tau in [0.1, .5, 1., 2., 4.]:
        f = pi/(4*tau)
        hv = np.diag([0, 3*f, 5*f])
        X = expm(1j*tau*hv)
        b = 1.
        center = 2.
        omega = min(b, pi/(2*tau))
        H = block_diag(hv, center*eye(2)+omega*eye(2)[::-1])
        U = expm(1j*tau*H)
        probs = []
        for q in [0, 1]:
            P = Y+q*np.outer(e[-1], e[-1])
            prefix = P@expm(-2j*tau*H)@P@g
            close(prefix[3], 1j/4)
            close(np.vdot(d[:3], X@prefix[:3]), 0.)
            probs.append(norm2(P@U@prefix))
        close(probs[1]-probs[0], np.sin(min(pi/2, b*tau))**2/16)


if __name__ == "__main__":
    exact_floor()
    for d in range(1, 5):
        for _ in range(4):
            model = Calibration(d)
            one(model)
            grid(model)
            curvature(model)
    print("16 calibrations, 32 optimal endpoints, 160 joint grid forecasts, "
          "32 curvatures and exact finite-delay checks passed")

