"""Six sharp settings measured twice. All channels here act on the full space."""
import numpy as np
from scipy.optimize import linprog


def close(x, y):
    assert np.linalg.norm(x - y) < 2e-9


def adj(x):
    return x.conj().T


def ray(v):
    return np.outer(v, v.conj())


def unitary(rng, n):
    return np.linalg.qr(rng.normal(size=(n, n)) + 1j*rng.normal(size=(n, n)))[0]


def check(rng, p, energy, chosen, optimize):
    n = len(p)
    g = unitary(rng, n)
    H = (g * energy) @ adj(g)
    rho = (g * p) @ adj(g)
    close(rho@H, H@rho)
    u = g[:, chosen] @ np.fft.ifft(np.eye(3))*np.sqrt(3)
    ps, es = p[chosen], energy[chosen]
    r = ps.mean()
    d = .4*(ps[0]-r)
    a = .6
    delta = ps @ (np.roll(es, -1)-np.roll(es, 1))
    j = delta*np.sqrt(3)/9
    # The first unitary dilates a generic channel, the second comparison
    # uses an arbitrary linear map which need not preserve the state.
    k = unitary(rng, 3*n)[:, :n].reshape(3, n, n)
    U, V = unitary(rng, n), unitary(rng, n)
    phi = lambda x: sum(b@x@adj(b) for b in k)
    response = lambda x: U@x@V + 2*x
    # A weak skew perturbation of state replacement. Kraus operators
    # follow from a factorization of its diagonal Choi block.
    A = np.outer(p, energy)-np.outer(energy, p)
    c = p.min()/(1+np.linalg.norm(A))
    if c == 0:
        tau = -1
        channels = (phi, response)
    else:
        tau = 2*r*c
        B = np.diag(p)-1j*c*A
        L = np.linalg.cholesky(B)
        ops = [(g*v)@adj(g) for v in L.T] + [
            np.sqrt(p[i])*np.outer(g[:, i], g[:, l].conj())
            for i in range(n) for l in range(n) if i != l]
        close(sum(adj(b)@b for b in ops), np.eye(n))
        best = lambda x: sum(b@x@adj(b) for b in ops)
        close(best(rho), rho)
        channels = (phi, response, best)

    def J(P, Q):
        return 2*np.trace(P@H@Q@rho).imag

    def T(P, Q, channel):
        return np.trace(Q@channel(P)).real

    def D(P, Q, channel):
        return T(P@rho@P, Q, channel)-T(Q@rho@Q, P, channel)

    def mass(P):
        return np.trace(P@rho).real

    cc = np.zeros(len(channels))
    sums = {s: np.zeros(len(channels)) for s in (1, -1)}
    bound = abs(a*d*tau*j)/(2*r)
    rows, rhs = [], []
    for i in range(3):
        x, y, z = np.roll(u, -i, axis=1).T
        P, Q, R = map(ray, (x, y, z))
        close(mass(P), r)
        close(J(P, Q), j)
        close(J(P, R), -j)
        for l, f in enumerate(channels):
            cc[l] += T(P, Q, f)-T(P, R, f)
        for s in (1, -1):
            X, Y = (ray((2*y+s*z)/np.sqrt(5)), ray((y+2*s*z)/np.sqrt(5)))
            opposite = ray((y-2*s*z)/np.sqrt(5))
            close(P+X+opposite, P+Q+R)
            close(X@opposite, np.zeros_like(X))
            close(X-Y, a*(Q-R))
            for O, sign in ((X, 1), (Y, -1)):
                close(mass(O), r+s*d)
                close(J(P, O), sign*a*j)
                for l, f in enumerate(channels):
                    value = D(P, O, f)
                    sums[s][l] += sign*value
                    if l == 2:
                        close(abs(value-tau*J(P, O)), bound)
                if optimize:
                    # Coordinates on Hermitian matrices. Redundancy is harmless.
                    vec = lambda m: np.r_[m.real.ravel(), m.imag.ravel()]
                    rows.append(mass(P)*np.kron(vec(P), vec(O))
                                -mass(O)*np.kron(vec(O), vec(P)))
                    rhs.append(tau*J(P, O))
    for s in (1, -1):
        close(sums[s], a*(2*r+s*d)*cc)
    if optimize:
        arr = np.vstack((rows, -np.array(rows)))
        result = linprog(np.r_[np.zeros(arr.shape[1]), 1.],
                         A_ub=np.c_[arr, -np.ones(len(arr))], b_ub=np.r_[rhs, -np.array(rhs)],
                         bounds=(None, None), method="highs")
        assert result.success
        close(result.fun, bound)


if __name__ == "__main__":
    rng = np.random.default_rng(293541)
    for n in (3, 4, 7, 11):
        for m in range(12):
            p = rng.uniform(.05, 1., size=n)
            p /= p.sum()
            check(rng, p, rng.normal(size=n), rng.choice(n, 3, replace=False), n < 5)
    for w in ([1, 0, 0], [.5, .5, 0], [1/3]*3):
        check(rng, np.array(w), np.array([3, -2, 0]), [0, 1, 2], True)
    print("51 systems, 27 minimax comparisons, 48 attaining channels and 612 tested pairs")
