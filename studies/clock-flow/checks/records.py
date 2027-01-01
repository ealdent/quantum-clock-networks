"""Actual stationary code, setting register, pointer reads and sector cost."""
from itertools import product

import numpy as np

from links import anchored, change, laplace
from resonance import bare, close
from wiring import block


def random_unitary(rng, n):
    m = rng.normal(size=(n,n)) + 1j*rng.normal(size=(n,n))
    return np.linalg.qr(m)[0]


def test_projection(rng):
    # No unitarity or clock diagonality on the touched coordinates.
    for n in range(2, 9):
        p = rng.uniform(.02, 1., n)
        p /= p.sum()
        for k in range(1, n):
            q = p[:k].sum()
            u = random_unitary(rng, 4)[:,0]
            frames = np.array([random_unitary(rng, 4) for _ in range(n)])
            W = (np.sqrt(p)[:,None,None]*frames).reshape(-1, 4)
            close(W.conj().T @ W, np.eye(4))
            for mode in ("scramble", "action", "filter"):
                a = u if mode != "filter" else np.zeros_like(u)
                z = W @ a
                if mode == "scramble":
                    z[:4*k] = random_unitary(rng, 4*k) @ (W @ u)[:4*k]
                else:
                    z[:4*k] = W[:4*k] @ (random_unitary(rng,4) @ u)
                m = W.conj().T @ z
                loss = np.linalg.norm(z - W @ m)**2
                left = (1.-q)*np.linalg.norm(m-a)**2
                assert left <= q*loss+1.e-10
                if mode != "scramble":
                    close(left, q*loss)
                if mode == "filter":
                    close(np.linalg.norm(m)**2, q*q)


def test_law(rng):
    # Multiple branches and arbitrary noncommuting gates. Extract every
    # frame from the changed Hamiltonian by a linear solve.
    edges = [(0,1),(1,2),(1,3),(3,4),(0,5)]
    n, m = 6, 3
    H = laplace(n, edges, [1.,-.7,.42,-.32,1.6])
    p = np.array([.12,.18,.24,.16,.1,.2])
    u = random_unitary(rng, m)[:,0]
    U = [random_unitary(rng,m) for _ in edges]
    X = anchored(change(H, edges, U), m)
    WX = (np.sqrt(p)[:,None,None]*X).reshape(-1, m)
    for j, side in enumerate([[1,2,3,4],[2],[3,4],[4],[5]]):
        q = p[side].sum()
        Y = U.copy()
        Y[j] = random_unitary(rng,m)
        F = X[edges[j][0]]
        A = F.conj().T @ Y[j].conj().T @ U[j] @ F
        W = anchored(change(H, edges, Y),m)
        WY = (np.sqrt(p)[:,None,None]*W).reshape(-1,m)
        # The new program block is orthogonal to the old one. A program
        # flip maps the old block onto the new tag without changing WX.
        mean = WY.conj().T @ WX
        close(mean, (1-q)*np.eye(m)+q*A)
        Q = WY @ WY.conj().T
        close(np.linalg.norm(WX @ u - Q @ WX @ u)**2, q*(1-q)*np.linalg.norm(u-A@u)**2)
        close(np.linalg.norm(WX @ u - WY @ u)**2, q*np.linalg.norm(u-A@u)**2)
        for v in range(n):
            correction = W[v] @ X[v].conj().T
            close(correction @ X[v], W[v])
            if v not in side:
                close(correction, np.eye(m))


def gates():
    A, B = np.zeros((2,)*8), np.zeros((2,)*8)
    for p,x,m,n in product(range(2), repeat=4):
        A[p,x,m^(p&x),n,p,x,m,n] = B[p,x,m,n^m,p,x,m,n] = 1
    return A.reshape(16,16), B.reshape(16,16)


def test_copy():
    A, B = gates()
    I = np.eye(16)
    path = [(0,1),(1,2)]
    T = change(laplace(3, path, [1.,1.]), path, [A,B])
    V = anchored(T, 16)
    close(V, np.array([I,A,B @ A]))
    close(V.reshape(-1,16).conj().T @ V.reshape(-1,16), 3*I)
    # One law, no changing control Hamiltonian. Witness comparing p=0,1
    # on data x=1 and blank memories. At the chosen mass q=1/2, flipping
    # only p gives exactly 1/2 stationary weight.
    p = np.array([.5,.3,.2])
    code = (np.sqrt(p)[:,None,None]*V).reshape(-1,16)
    switched = (np.kron(np.eye(3),np.kron([[0,1],[1,0]],np.eye(8))) @ code)[:,4]
    close(np.linalg.norm(code.conj().T @ switched)**2, .5)
    close(abs(code[:,12].conj() @ switched)**2, .25)
    close(np.argmax(abs(V[:,:,12]), axis=1), [12,14,15])
    close(np.argmax(abs(V[:,:,4]), axis=1), [4,4,4])
    # Nine-position loop with a reversible witness on both sides.
    H = bare(np.zeros(9), 1, range(8))
    Z = np.zeros_like(I)
    K = block(H,[Z,A,Z,B,Z,B,Z,A,Z])
    X = anchored(K,16)
    close(X[::2],np.array([I,1j*A,-B@A,-1j*A,I]))
    for j in range(9):
        close(X[j].conj().T @ X[j], (.5 if j%2 else 1.)*I)
    W = X.reshape(-1,16)/np.sqrt(7)
    close(W.conj().T @ W,I)
    close(np.linalg.eigvalsh(K)[np.abs(np.linalg.eigvalsh(K))<1.e-9],np.zeros(16))
    # Read the data and reference after tracing memories. Copying to one
    # or two memories gives the same unread channel, including coherence
    # with an external reference, despite the different records.
    entangled = (np.outer(I[:,8],[1.,0.])+np.outer(I[:,12],[0.,1.]))/np.sqrt(2)
    targets = [[1.,0.],[.5,.5]]
    for j, gate in enumerate((A,B@A)):
        y = (gate @ entangled).reshape(2,2,2,2,2)[1]
        reduced = np.einsum("xmnr,ymns->xrys",y,y.conj()).reshape(4,4)
        close(reduced,np.diag([.5,0,0,.5]))
        close((abs(y)**2).sum(axis=(0,1,3)), targets[j])
        close((abs(y)**2).sum(axis=(0,2,3)), [.5,.5])
        if j:
            for x in [0,1]:
                close(abs(y[x,x,x,x])**2,.5)


if __name__ == "__main__":
    seed = np.random.default_rng(3238)
    test_projection(seed)
    test_law(seed)
    test_copy()
    print("PASS 28 supports x 3 branch types, 5 noncommuting edits, program loss 1/2")
    print("PASS 3-site open and 9-site closed records, entangled unread-channel control")
