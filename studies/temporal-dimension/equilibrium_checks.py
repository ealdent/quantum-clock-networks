"""Run with Python 3 and NumPy. Numerical checks for Appendix A."""
from itertools import combinations, product
from functools import reduce
import numpy as np

I = np.eye(2)
X = np.array([[0., 1.], [1., 0.]])
Y = np.array([[0., -1j], [1j, 0.]])
Z = np.diag([1., -1.])
P = np.diag([0., 1.])
paulis = (X, Y, Z)
rng = np.random.default_rng(30153)


def embed(n, ops):
    return reduce(np.kron, [ops.get(j, I) for j in range(n)])


def response(H, ops, beta):
    """Differentiate log Z by spectral divided differences."""
    e, u = np.linalg.eigh(H)
    p = np.exp(-beta * (e - e[0]))
    p /= p.sum()
    gap = abs(e[:, None] - e[None, :])
    dd = np.maximum(p[:, None], p[None, :])
    dd *= np.divide(np.expm1(-beta*gap), gap,
                    out=np.full_like(gap, -beta), where=gap > 0)
    z = u.conj().T @ np.asarray(ops) @ u
    means = np.einsum("iaa,a->i", z, p)
    hessian = (np.einsum("iab,jba,ab->ij", z, z, dd)
               + beta * np.outer(means, means)).real
    return means.real, hessian


def chi(H, ops, beta):
    return response(H, ops, beta)[1]


def predicted_chain(probes, terms, w):
    """Contract a chain with local pins |0><0| and their reduced resolvents."""
    a, b = probes
    for j, link in enumerate(terms):
        a = sum(-2*np.real(a[0, 1]*op1[1, 0]) * op2 * c/w[j]
                for op1, op2, c in link)
    return -2*np.real(a[0, 1]*b[1, 0])/w[-1]


def check_chains():
    print("Chain endpoint susceptibilities at beta=0.7")
    print("distance  expected exponent   measured exponent      scaled coefficient ratio")
    for n in range(2, 7):
        ops = [embed(n, {j:X}) for j in (0, n-1)]
        W = sum(embed(n, {j:P}) for j in range(n))
        H = sum(embed(n, {j:X, j+1:X}) for j in range(n-1))
        vals = np.array([chi(H+t*W, ops, .7)[0,1] for t in (22., 44.)])
        exponent = np.log2(abs(vals[0]/vals[1]))
        ratio = vals[-1]*(-22.)**n
        assert abs(exponent-n) < .03 and abs(ratio-1) < .005
        print("%5d %13d %21.3f %28.4f" % (n-1, n, exponent, ratio))
    # Independent tests for complex couplings with oblique endpoint probes.
    count = 0
    for n in range(2, 6):
        loops = 0
        while loops < 4:
            w = rng.uniform(.8, 1.4, n)
            W = sum(w[j]*embed(n, {j:P}) for j in range(n))
            terms = [[(a, b, rng.normal()*.23) for a in paulis for b in paulis]
                     for _ in range(n-1)]
            H = sum(c*embed(n,{j:a, j+1:b})
                    for j, link in enumerate(terms) for a,b,c in link)
            local = (X+.25*Z, X-.4*Y)
            pred = predicted_chain(local, terms, w)
            if abs(pred) < .07:
                continue
            ops = [embed(n,{j:a}) for j,a in zip((0,n-1),local)]
            # Extrapolate scaled coefficients quadratically in inverse field.
            a,b,c = [chi(H+t*W, ops, 2.)[0,1]*t**n for t in (30.,60.,120.)]
            limit = (8*c-6*b+a)/3
            assert abs(limit/pred-1) < .01
            loops += 1
            count += 1
    print(count, "complex chain coefficients checked to 1 percent.")


def check_general():
    n = 5
    H = (embed(n,{0:X,1:X,2:Z}) + .8*embed(n,{2:Y,3:Z})
         + .3*embed(n,{0:X,1:Z}) + .5*embed(n,{4:Y}))
    # Site 4 is disconnected. Site 0 and site 3 are at distance 2.
    ops = [embed(n,{i:X+.4*Y+.2*Z}) for i in range(n)]
    for k in range(16):
        background = sum(rng.normal()*.3*embed(n,{i:q})
                         for i in range(n) for q in paulis)
        a = chi(H+background,ops,1.2)
        assert np.max(abs(a-a.T)) < 1e-11
        assert np.max(np.linalg.eigvalsh(a)) < -1e-8
        assert np.max(abs(a[4,:4])) < 1e-11
        assert min(abs(a[i,j]) for i,j in combinations(range(4),2)) > 1e-10
    print("16 hypergraph backgrounds passed clique, reciprocity and rank tests.")
    # Multiple shortest paths can cancel exactly for exceptional pins.
    diamond = (embed(4,{0:X,1:X}) + embed(4,{1:X,3:X}) +
               embed(4,{0:X,2:X}) - embed(4,{2:X,3:X}))
    endpoints = [embed(4,{j:X}) for j in (0,3)]
    for w2 in (1., 2.):
        w = [1.,1.,w2,1.]
        W = sum(w[j]*embed(4,{j:P}) for j in range(4))
        for t in (35.,70.):
            x = chi(diamond+t*W, endpoints, 1.)[0,1] * t**3
            assert abs(x-(-8*(1-1/w2))) < .03
    print("Opposite-sign diamond paths cancel for equal pins and separate for unequal pins.")


def check_inversion():
    """Reconstruct a dense three-qubit Hamiltonian in the Pauli basis."""
    labels = list(product(range(4), repeat=3))
    basis = np.array([reduce(np.kron, [(I, X, Y, Z)[i] for i in label])
                      for label in labels])
    coeffs = rng.normal(size=len(basis))*.1
    H = np.einsum("i,iab->ab", coeffs, basis)
    ops = [embed(3, {i:Z}) for i in range(3)]
    w = np.array([.9, 1., 1.15])
    settings = [(I+b)/2 for b in (Z, X, (X+Z)/np.sqrt(2), (Y+Z)/np.sqrt(2))]
    pairs = list(combinations(range(3), 2))
    rows, data = [[], []], [[], []]
    for pins in product(settings, repeat=3):
        W = sum(w[i]*embed(3, {i:I-p}) for i, p in enumerate(pins))
        base = np.array([np.trace(Z@p).real for p in pins])
        T = [Z@p+p@Z-2*m*p for p, m in zip(pins, base)]
        for k, groups in enumerate(([(i,) for i in range(3)], pairs)):
            for group in groups:
                measurement = reduce(np.kron, [T[i] if i in group else pins[i]
                                               for i in range(3)])
                rows[k].append(np.einsum("ij,bji->b", measurement, basis).real)
        estimates = []
        for t in (40., 80., 160.):
            means, matrix = response(H+t*W, ops, .7)
            estimates.append(np.r_[-t*w*(means-base),
                                    [t*t*w[i]*w[j]*matrix[i,j] for i,j in pairs]])
        a,b,c = estimates
        limit = (8*c-6*b+a)/3
        data[0].extend(limit[:3])
        data[1].extend(limit[3:])
    for k in range(2):
        mask = [np.count_nonzero(label) >= k+1 for label in labels]
        fit, _, rank, _ = np.linalg.lstsq(np.array(rows[k]), data[k], rcond=1e-12)
        assert rank == sum(mask)
        error = np.max(abs(fit - coeffs*mask))
        assert error < .001
        print(f"{rank} coefficients recovered from order-{k+1} responses "
              f"with maximum absolute error {error:.2g}.")


if __name__ == "__main__":
    check_chains()
    check_general()
    check_inversion()
