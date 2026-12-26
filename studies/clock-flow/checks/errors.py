"""Noisy inverse calibration, nominal rank ordering and perturbed products."""
from itertools import combinations

import numpy as np

from resonance import bare, close, response, scalar_response, signs
from rivals import ceilings
from wiring import block


def allowed_entry(h, b, r, s, F, G, err):
    m = h*h + b*b

    def residual(u, v):
        return (abs((2*u-v)/u**2 - 2*h + m*v) + abs(m-1/u**2)*err)/2

    gap = abs(F-G)-2*err
    if gap <= 0:
        return np.inf
    R, T = residual(r, F), residual(s, G)
    dm = 2*(R+T)/gap
    da = R + (abs(F)+err)*dm/2
    db = (dm+(2*abs(h)+da)*da)/b
    return np.hypot(da, db)


def random_error(n, scale, rng):
    z = rng.uniform(-1., 1., (n,n)) + 1j*rng.uniform(-1., 1., (n,n))
    return scale * np.triu(z, 1) + scale * np.triu(z, 1).conj().T


def scan(H, d, b, r):
    u = r/b
    t = u/(1-d[1:]*u)
    f = scalar_response(H, t)
    return b*f/(1-d[0]*f)


def noisy_pairs(H, d, b, noise, rng):
    n = len(H)-1
    r, s = .17, -.23
    h = d[0]
    bound = 0.
    for i, j in combinations(range(n), 2):
        def read(y):
            u = np.zeros(n)
            u[[i,j]] = y
            t = u/(1-(d[1:]+h)*u)
            return scalar_response(H, t) + rng.uniform(-noise, noise)
        bound = max(bound, allowed_entry(h, b, r, s, read(r), read(s), noise))
    return bound


def contact(T, d, b):
    I = np.eye(len(T))
    return (I+(d+1j*b)*T) @ np.linalg.inv(I+(d-1j*b)*T)


def return_error(H, d, b, E, order, rng):
    n = len(order)
    z = rng.normal(size=(n,3,3)) + 1j*rng.normal(size=(n,3,3))
    V = .05*(z + z.conj().transpose(0,2,1))
    V0 = -response(H, V)
    # The solution is exact in the perturbed physical law, on every input.
    A = block(H, [V0, *V])
    assert np.linalg.matrix_rank(A, tol=1.e-9) == 3*n
    G = contact(V0, d[0], b)
    for i in order:
        G = contact(V[i], d[i+1], b) @ G
    close(G.conj().T @ G, np.eye(3))
    error = np.linalg.norm(G - np.eye(3), 2)
    radius = np.linalg.norm(E, np.inf)
    t = 2*n*radius
    assert t < b
    assert error <= t/(b-t) + 1.e-11
    return error


def main():
    rng = np.random.default_rng(26004)
    b, noise = .87, 3.e-8
    r = np.array([.13, .17, .12, .16, .11])
    n = len(r)
    tau = 2.
    assert np.arctan(tau*r).sum() < np.pi/2
    target = np.tan(np.arctan(r).sum())
    runner_up = max(ceilings(np.arctan(r)))
    d = np.r_[.13, np.arange(n)*.127+7.4]
    assert allowed_entry(d[0], b, .17, .17, .4, .4, noise) == np.inf
    trials = accepted = 0
    for scale in (1.e-6, 1.e-3, .01):
        good = 0
        for _ in range(40):
            order = rng.permutation(n)
            S = signs(order)
            E = random_error(n, scale, rng)
            for ordered in (True, False):
                if not ordered:
                    a, c = order[[0,2]]
                    S[a,c] *= -1
                    S[c,a] *= -1
                H = bare(d, b, order, S+E/(1j*b))
                bound = noisy_pairs(H, d, b, noise, rng)
                assert abs(E).max() <= bound < b
                eps = tau/(tau-1)*r.sum()*bound/b
                assert eps < 1
                ideal = scan(bare(d, b, order, S), d, b, r)
                actual = scan(H, d, b, r)
                assert (1-eps)*actual <= ideal + 1.e-12
                measured_lower = actual + rng.uniform(-noise,noise)-noise
                result = (1-eps)*measured_lower > runner_up
                assert not result or ordered
                if ordered:
                    close(ideal, target)
                    good += int(result)
                    assert return_error(H, d, b, E, order, rng) > 1.e-10
                trials += 1
        accepted += good
        print(f"Entry perturbation scale {scale:g}. Ordered cases certified {good}/40.")
    assert 40 <= accepted < 120
    print(f"{trials} experiments. No false certifications. 120 perturbed qutrit returns bounded.")


if __name__ == "__main__":
    main()
