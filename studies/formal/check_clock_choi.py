"""Stress the uniqueness of the optimal successful phase-cloning map.

The two central shifts give a 2x2 Hermitian coefficient matrix. Keep
average success fixed and vary all three real directions independently.
In odd dimension merge the two identical shifts into one.
"""
import numpy as np

from check_clock_cloning import close, filters


def trial(d, a):
    ops, p = filters(d, a)
    K = np.stack(ops)
    # The smaller Gram matrix has the same nonzero eigenvalues as the
    # Choi matrix of the map. This avoids constructing a d^3 by d^3 array.
    gram = K.reshape(2, -1) @ K.reshape(2, -1).T
    close(gram.diagonal(), [d*p/2]*2)
    assert np.linalg.matrix_rank(gram, tol=1e-10) == 2-d%2
    if d % 2:
        close(K[0], K[1])
        return 0
    close(gram, np.eye(2)*d*p/2)
    low, high = (d-1)//2, d//2
    # The input effect of sum_ij C_ij K_i rho K_j^*.
    products = np.einsum("jta,itb->ijab", K, K)

    def effect(C):
        return np.einsum("ij,ijab->ab", C, products)

    I = np.eye(2)
    cols = [low, high]
    close(effect(I)[np.ix_(cols, cols)], I)
    X = np.array([[0, 1], [1, 0]])
    Y = np.array([[0, -1j], [1j, 0]])
    Z = np.diag([1, -1])
    directions = [X, Y, Z, (X-Y+Z)/np.sqrt(3)]
    responses = []
    for D in directions:
        # The central principal block alone detects all three directions.
        u = effect(D)[np.ix_(cols, cols)]
        close(u, u.conj().T)
        close(np.trace(u), 0)
        responses.append([u[0, 0].real, u[1, 0].real, u[1, 0].imag])
        for t in (-1., -.01, .01, 1.):
            C = I+t*D
            assert np.linalg.eigvalsh(C)[0] >= -1e-12
            M = effect(C)
            close(np.trace(M)/d, p)
            # This remains completely positive but is no longer trace-nonincreasing.
            assert np.linalg.eigvalsh(M[np.ix_(cols, cols)])[-1] > 1+1e-10
    assert np.linalg.matrix_rank(responses[:3], tol=1e-10) == 3
    return 4*len(directions)


def main():
    count = [trial(d, a) for d in range(1, 17) for a in (0., .25, 1., 8., 33., 100.)]
    print(f"{len(count)} successful maps   single Kraus {count.count(0)}"
          f"   two Kraus {len(count)-count.count(0)}")
    print(f"{sum(count)} positive perturbations preserved mean acceptance"
          " and violated a central input bound")


if __name__ == "__main__":
    main()
