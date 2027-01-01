"""Independent finite checks of the smoothing and adaptive register estimates."""
import numpy as np
from numpy.linalg import norm


def unitary(matrix):
    vals, basis = np.linalg.eigh(matrix)
    return (basis*np.exp(1j*vals))@basis.conj().T


def draw(n, rng):
    x = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
    x = x+x.conj().T
    return x/norm(x, 2)


def smoothing():
    rng = np.random.default_rng(41875)
    for n in [2, 5, 15, 30]:
        freq = np.geomspace(.05, 500, n)
        diff = freq[:, None]-freq
        identity = np.eye(n)
        x = rng.normal(size=n)+1j*rng.normal(size=n)

        def graph(z):
            return norm(z)+norm(freq*z)

        for t in np.geomspace(.001, 3, 12):
            window = np.exp(.5j*t*diff)*np.sinc(.5*t*diff/np.pi)
            a, b = draw(n, rng), draw(n, rng)
            A, B = window*a, window*b
            assert norm(1j*diff*B-np.expm1(1j*t*diff)/t*b) <= 3.e-12
            assert norm(diff*B, 2) <= 2/t+1.e-13
            P, Q = (np.linalg.inv(identity-1j*z) for z in [A, B])
            assert graph(Q@x) <= (1+2/t)*graph(x)
            assert graph(2*(P-Q)@x) <= 2*(1+2/t)*graph((B-A)@P@x)+1.e-10
            shift = norm((A-B)@x)
            assert shift <= norm(a-b, 2)*norm(x)+1.e-12
            assert norm((2*Q-identity).conj().T@(2*Q-identity)-identity) < 1.e-12

    # Physical errors can vanish while derivative errors diverge.
    for k in [10, 100, 1000]:
        y = np.array([np.cos(1/k), np.sin(1/k)])
        smooth = np.sinc(k*k/(2*np.pi))
        assert norm(y-[1., 0.]) <= 1/k
        assert k*k*y[1] > .99*k
        assert abs(k*k*y[1]*smooth) <= 2/k


def tree():
    rng = np.random.default_rng(184)
    cutoff, n = 4, 7
    h = np.array([0., .08, .1, .8, 21., 40., 200.])
    tol = .025
    code = [0, 1, 2, 3, 7, 8, 9, 10]
    ideal = np.eye(n, dtype=complex)[:1]
    actual = ideal.copy()
    for step in range(13):
        leaf_tol = tol*2**(-1.5*(step+1))
        menus = []
        for setting in range(3):
            gate = np.eye(2*n, dtype=complex)
            gate[np.ix_(code, code)] = unitary(2*draw(2*cutoff, rng))
            phys = unitary(.97*leaf_tol/(1+h[-1])*draw(2*n, rng))@gate
            menus.append((gate[:, :n], phys[:, :n]))
        # Fix a different menu selection at each prior transcript.
        policy = rng.integers(0, len(menus), size=len(ideal))

        def apply(x, which):
            y = np.empty((len(x), 2*n), complex)
            for i, pair in enumerate(menus):
                use = policy == i
                y[use] = x[use]@pair[which].T
            return y.reshape(-1, n)

        new = apply(actual, 1)
        dev = new-apply(actual, 0)
        assert (norm(dev, axis=1)+norm(h*dev, axis=1)).max() <= leaf_tol
        actual, ideal = new, apply(ideal, 0)
        err = norm(actual-ideal, axis=1)+norm(((actual-ideal)*h)[:, cutoff:], axis=1)
        p, q = [norm(x, axis=1)**2 for x in [ideal, actual]]
        assert max(abs(p.sum()-1), abs(q.sum()-1)) < 1.e-13
        assert norm(err) <= tol*(1-2**(-step-1))
        assert .5*abs(p-q).sum() <= norm(err)
        assert norm(h*actual) <= norm(h*ideal)+(1+h[cutoff-1])*norm(err)


if __name__ == "__main__":
    smoothing()
    tree()
    print("48 spectral windows, 3 high-energy tails and an adaptive binary tree with 8,192 final leaves")
