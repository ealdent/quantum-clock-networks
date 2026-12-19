"""D1-D5 synthetic process checks. No external data required."""
from itertools import product, permutations
import numpy as np

rng = np.random.default_rng(31861)


def iso(n, k):
    a = rng.standard_normal((n, k)) + 1j*rng.standard_normal((n, k))
    q, r = np.linalg.qr(a)
    z = r.diagonal()
    return q*(z/np.abs(z))


def scaled_choi(i, o, env=3):
    a = iso(o*env, i).reshape(o, env, i)
    j = o*np.einsum("eki,fkj->iejf", a, a.conj())
    assert np.allclose(np.einsum("ieje->ij", j), o*np.eye(i))
    return j.reshape(i*o, i*o)


def state(d, p):
    # Flag in the incoming A port, environment dimension 2d.
    u = np.zeros((2*d, d, d, d, 2*d), complex)
    for a, b in product(range(d), repeat=2):
        u[0, a, a, b, b] = np.sqrt(p)/d
        u[d+b, a, 0, b, d+a] = np.sqrt(1-p)/d
    return u


def frames():
    cases = 0
    for d, p in product([2, 3, 4], [1.0, .999, .7, .5, 0.0]):
        u = state(d, p)
        v = u.reshape(-1, 2*d)
        r = v @ v.conj().T
        env = v.T @ v.conj()
        eig = np.linalg.eigvalsh(env)
        assert np.isclose(eig[-1], max(p, 1-p)/d)
        assert np.linalg.matrix_rank(env) == (d if p in [0, 1] else 2*d)
        for _ in range(8):
            test = np.kron(scaled_choi(2*d, d), scaled_choi(d, d))
            assert np.isclose(np.einsum('ij,ji', r, test), 1)
            # Jacobi orthogonal packing on product output frames
            a = iso(d, d)
            b = iso(d, d)
            m = d*np.einsum("iajbe,ak,bk->kije", u, a, b).reshape(d, -1, 2*d)
            c = np.array([t.T @ t.conj() for t in m])
            assert np.allclose(np.trace(c, axis1=1, axis2=2), 1)
            assert all(np.linalg.norm(c[i] @ c[j]) < 1e-10
                       for i, j in permutations(range(d), 2))
            assert np.linalg.eigvalsh(sum(c))[-1] <= 1 + 1e-10
            for t in c:
                assert np.linalg.matrix_rank(t) == (1 if p in [0, 1] else 2)
                assert np.isclose(1-np.trace(t@t), 2*p*(1-p))
            cases += 1
    print('Ports: checked', cases, 'joint channel normalizations and environmental frames.')


def terms():
    # The D5 example has one outgoing factor per term. A nonconstant
    # stack is forbidden if all occupied sites have some outgoing factor.
    for n in range(2, 6):
        for k in range(1, n+1):
            fail = sum(set(range(n)) <= set(t)
                       for t in product(range(-1, n), repeat=k))
            assert fail == (0 if k < n else len(list(permutations(range(n)))))
    # Directly sum the two-copy normalization in the binary two-lab case.
    gamma = .3
    rows = list(product([-1, 1], repeat=4))
    prob = lambda r: (1 + gamma*(r[1]*r[2] + r[0]*r[3]))/16
    for s, t in product([-1, 1], repeat=2):
        z = sum(prob(a)*prob(b)*(1+s*a[1]*b[0])*(1+t*b[3]*a[2])
                for a, b in product(rows, repeat=2))
        assert np.isclose(z, 1+s*t*gamma**2)
    print('Ports: n-copy term tests through n=5, four explicit two-copy contractions.')


if __name__ == '__main__':
    frames()
    terms()
