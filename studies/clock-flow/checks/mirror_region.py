"""Endpoint cases and independent product rates on a common, pure, finite source."""
import numpy as np


def adj(x):
    return x.conj().T


def close(x, y):
    np.testing.assert_allclose(x, y, rtol=1e-10, atol=1e-10)


def control(p, z=1., w=1.):
    s = np.sqrt(1-p*p)
    return np.array([[p, s*w], [s*z, -p*z*w]])


def rate(m, u, c):
    return np.linalg.norm(u @ m - m @ c.T, 'fro')**2/4


def check(zone, a, b, c, d):
    p, q, r, t = 1-2*np.array([a, b, c, d])
    for x in (r, t):
        assert (x+p*q)**2 <= (1-p*p)*(1-q*q)+1e-10
    assert min(c, d) >= (1-a-b)**2-1e-10
    assert (a+b+c)/3 >= .25-1e-10
    assert (a+b+c+d)/4 >= 7/32-1e-10
    zone.append((a, b, c, d))


def experiment():
    rng = np.random.default_rng(951728)
    # Half-period shift, exchange, occupied levels 00/11, neutral qubit.
    u = np.diag([1, 1, -1, -1])
    v = np.eye(4)[[3, 1, 2, 0]]
    r = np.diag([.5, 0., 0., .5])
    m = np.kron(np.sqrt(r), [[1., 0.]])
    h = np.diag([0., -1., 1., 0.])
    charge = np.kron(h, np.eye(2))
    close(m @ adj(m), r)
    close(h @ m, m @ charge)
    zone = []
    grid = np.array([-1., -.98, -.5, 0., .25, .5, .98, 1.])
    for p in grid:
        for q in grid:
            for x, y in [(0, 0), (np.pi, np.pi), (np.pi, 0), rng.uniform(0, 6., 2)]:
                z, w = np.exp(1j*np.array([x, y]))
                c = np.kron(u.T, control(p))
                e = np.kron(v.T, control(q, z, w))
                for op in [c, e]:
                    close(adj(op) @ op, np.eye(8))
                    close(charge @ op, op @ charge)
                out = [rate(m, a, b) for a, b in [(u, c), (v, e), (u @ v, c @ e), (v @ u, e @ c)]]
                rad = np.sqrt((1-p*p)*(1-q*q))
                close(1-2*np.array(out), [p, q, -p*q-rad*z.real, -p*q-rad*w.real])
                check(zone, *out)
    for target in [[.25]*4, [.375, .375, .0625, .0625], [.01, .01, .9604, .9604]]:
        assert np.min(np.linalg.norm(np.array(zone)-target, axis=1)) < 1e-10

    # Arbitrary joint sources, including mixed ones, with no assumption
    # that the two hidden unitaries factor into clock and qubit parts.
    for j in (1, 2, 3, 8):
        for _ in range(25):
            ops = [np.linalg.qr(rng.normal(size=(j, j))+1j*rng.normal(size=(j, j)))[0]
                   for _ in range(2)]
            c, e = ops
            n = rng.normal(size=(4*j, 4))+1j*rng.normal(size=(4*j, 4))
            n[j:3*j] = 0
            n /= np.linalg.norm(n)
            values = [np.linalg.norm((np.kron(a, np.eye(j))-np.kron(np.eye(4), b)) @ n)**2/4
                      for a, b in [(u, c), (v, e), (u @ v, c @ e), (v @ u, e @ c)]]
            check(zone, *values)
    print("256 stationary instances and 100 mixed extensions, both word orders and sharp calibration")


if __name__ == "__main__":
    experiment()
