"""Finite stress tests of the spectral and partial-link experiments.

Every reported response is a kernel of the simultaneously changed matrix.
The comparison with lists is done only after the physical solve.
"""
from itertools import combinations, product
from math import factorial

import numpy as np

from resonance import bare, close


def change(H, edges, gates):
    """Actual entries of H, without assuming a separate positive edge term."""
    m = len(gates[0])
    J = np.kron(H, np.eye(m))
    for (i, j), U in zip(edges, gates, strict=True):
        a = slice(m*i, m*i+m)
        b = slice(m*j, m*j+m)
        J[b, a] = H[j,i]*U
        J[a, b] = H[i,j]*U.conj().T
    close(J, J.conj().T)
    return J


def shift(H, edges, phases):
    H = np.array(H, complex)
    for (i, j), z in zip(edges, phases, strict=True):
        H[j,i] *= z
        H[i,j] *= np.conj(z)
    return H


def anchored(H, m=1):
    X = np.vstack((np.eye(m), np.linalg.solve(H[m:,m:], -H[m:,:m])))
    close(H @ X, 0)
    return X.reshape((-1,m,m))


def connected(n, edges):
    found = {0}
    for _ in range(n):
        for i, j in edges:
            if {i,j} & found:
                found.update([i,j])
    return len(found) == n


def laplace(n, edges, weights):
    J = np.zeros((n,n), complex)
    for (i, j), g in zip(edges, weights, strict=True):
        J[i,j], J[j,i] = -g, -np.conj(g)
    J -= np.diag(J.sum(axis=1))
    close(J, J.conj().T)
    return J


def test_det(H, edges):
    n = len(H)
    G = np.linalg.pinv(H, hermitian=True)
    close(H @ G, np.eye(n)-1/n)
    minors = np.linalg.det(H[1:,1:])
    assert abs(minors) > 1.e-7
    graph_defect = 0.
    estimates = []
    for i, j in edges:
        g = -H[i,j]
        R = (G[i,i]+G[j,j]-G[i,j]-G[j,i]).real
        pair = []
        for z in [1j,-1j]:
            J = shift(H, [(i,j)], [z])
            val = np.linalg.det(J)/minors
            close(val, 2*g.real-2*z.imag*g.imag-2*abs(g)**2*R)
            pair.append(val.real)
        a = sum(pair)/4
        b = (pair[1]-pair[0])/4
        close(b, g.imag)
        graph_defect += (b*b+g.real*a)/abs(g)**2 + 2*b*G[i,j].imag
        estimates.append((max(map(abs,pair))/2,abs(g)))
    close(graph_defect, len(edges)-n+1)
    upper = sum(t/w + (t/w)**2 + 2*t*np.linalg.norm(G,2) for t,w in estimates)
    assert graph_defect <= upper + 1.e-8
    return max(t for t,_ in estimates) < 1.e-8


def recovered(H, edges):
    # The orientation is arbitrary. The far side is the one away from 0.
    sets = []
    for link in edges:
        phi = anchored(shift(H, [link], [1j])).ravel()
        close(abs(phi), 1)
        sets.append(set(np.where(abs(phi-1) > .5)[0]))
    return sets


def words(n, D):
    return [sorted([i for i,d in enumerate(D) if v in d],
                   key=lambda i: -len(D[i])) for v in range(n)]


def check_lists(H, edges, D, rng):
    n = len(H)
    order = words(n, D)
    assert order[0] == []
    oriented = []
    for e, (i,j) in enumerate(edges):
        if i in D[e]:
            i, j = j, i
        assert j in D[e] and i not in D[e]
        assert order[i]+[e] == order[j]
        oriented.append((i,j))
    assert len(set(map(tuple,order))) == len(edges)+1
    overlap = all(x & y for x,y in combinations(D, 2))
    assert overlap == (max(map(len,order)) == len(edges))
    U = [np.linalg.qr(rng.standard_normal((3,3))+1j*rng.standard_normal((3,3)))[0]
         for _ in edges]
    J = change(H, oriented, U)
    states = anchored(J, 3)
    for v in range(n):
        W = np.eye(3)
        for i in order[v]:
            W = U[i] @ W
        close(states[v], W)
        close(states[v].conj().T @ states[v], np.eye(3))
    return int(overlap)


def small_graphs(rng):
    for n in range(2,6):
        pairs = list(combinations(range(n), 2))
        trials = accepted = lines = 0
        for bits in product([0,1], repeat=len(pairs)):
            edges = [e for e,w in zip(pairs,bits) if w]
            if not connected(n, edges):
                continue
            trials += 1
            H = laplace(n, edges, rng.uniform(.5,1.5,len(edges)))
            passes = test_det(H, edges)
            assert passes == (len(edges) == n-1)
            if passes:
                accepted += 1
                D = recovered(H, edges)
                lines += check_lists(H, edges, D, rng)
                weights = rng.uniform(.5,1.5,len(edges))*rng.choice([-1,1],len(edges))
                alt = laplace(n, edges, weights)
                assert test_det(alt, edges)
                assert recovered(alt, edges) == D
                check_lists(alt, edges, D, rng)
        assert accepted == n**(n-2)
        assert lines == factorial(n-1)
        print(f"{n} positions. Connected {trials}, all link tests pass {accepted}, "
              f"single line from fixed root {lines}.")


def crossing():
    edges = [(0,2), (0,3)]
    # Duplicate 00, then 10,01,11. Untested terms vanish on affine functions.
    Z = np.array([[1.,-1,0,0,0],[0,1,-1,-1,1]])
    H = laplace(5, edges, [1,1]) + Z.T@Z
    assert H[0,2] == H[0,3] == -1
    assert recovered(H, edges) == [{2,4},{3,4}]
    for z,w in product([1.,1j,-1j], repeat=2):
        x = anchored(shift(H,edges,[z,w])).ravel()
        close(x, [1,1,z,w,z+w-1])
        if z == w and z != 1:
            close(abs(x[4])**2, 5.)
        else:
            close(abs(x), 1)
    print("Crossing example. Every phase pair has a mode. The joint weights expose the failure.")


def hidden(rng):
    # Six positions in three pairs, with a positive residual coupling the
    # first and last contrasts. This leaves physical cycles outside the test.
    D = np.array([[1.,-1,0,0,0,0],[0,0,1,-1,0,0],[0,0,0,0,1,-1]])
    R = np.array([[1,0,.3j],[0,2,0],[-.3j,0,1]])
    links = [(0,2),(2,4)]
    H = laplace(6,links,[1,1]) + D.T @ R @ D
    assert np.min(np.linalg.eigvalsh(H)[1:]) > 0
    assert abs(H[0,4]) > .1
    assert recovered(H,links) == [{2,3,4,5},{4,5}]
    for z,w in product([1j,-1j],repeat=2):
        close(anchored(shift(H,links,[z,w])).ravel(), [1,1,z,z,z*w,z*w])
    assert check_lists(H, links, recovered(H,links), rng)
    # The untwisted ground mode may also have nonuniform weights and complex phases.
    psi = rng.uniform(.5,1.5,6)*np.exp(1j*rng.uniform(-3,3,6))
    psi /= np.linalg.norm(psi)
    V = np.diag(1/psi)
    J = V.conj().T @ H @ V
    sol = anchored(shift(J,links,[1j,-1j])).ravel()
    close(abs(sol/np.linalg.norm(sol)),abs(psi))
    print("Uncontrolled cycle. All named tests pass. Joint qutrit replacements still factor.")


def phase_control():
    # A genuine circulating current and a real signed cancellation.
    J = laplace(3, [(0,1),(1,2),(2,0)], [1+.2j,1+.2j,1+.2j])
    assert not test_det(J, [(0,1),(1,2),(2,0)])
    # In the ordered dense family, nearest links are not all physical links.
    H = bare(np.ones(6),1.,range(5))
    rim = [(i,(i+1)%6) for i in range(6)]
    all_links = list(combinations(range(6), 2))
    assert not test_det(H, all_links)
    for e in rim:
        for z in [1j,-1j]:
            # Some solutions have a node at the chosen root.
            vals, vecs = np.linalg.eigh(shift(H,[e],[z]))
            assert np.count_nonzero(abs(vals) < 1.e-9) == 1
            x = vecs[:, np.argmin(abs(vals))]
            assert abs(x[e[0]]) > .1
            assert np.ptp(abs(x)) > .1
    print("Both signs retain zero on each of six selected rim links. The other nine links matter.")


def main():
    rng = np.random.default_rng(26005)
    small_graphs(rng)
    crossing()
    hidden(rng)
    phase_control()


if __name__ == "__main__":
    main()
