"""The unknown internal directions need not form classical sectors.
Build the complete Hermitian challenge and compare its nullity with
the rank prediction, including poles of the interior response.
"""
import numpy as np
from scipy.linalg import block_diag

from resonance import close, signs


def extended(K,n,d,m):
    return np.einsum('iajb,kl->ikajlb',K.reshape(n,d,n,d),np.eye(m)).reshape(n*m*d,-1)


def trial(K,L,n,d,lam,overlap):
    # Each tag is the corresponding column of an invertible square root.
    m = n*d
    Gram = (1.-overlap)*np.eye(n)+overlap
    alpha = np.linalg.cholesky(Gram).T
    J = np.vstack([np.eye(m)]*n)
    P = np.kron(block_diag(*[v[:,None] for v in alpha.T]),np.eye(d))
    D = P.conj().T
    Q = D @ J
    close(D @ P, np.eye(m))
    X = extended(K,n,d,n)
    M = D @ X @ P
    Lm = D @ extended(L,n,d,n) @ P
    close(M, np.kron(Gram,np.ones((d,d)))*K)
    theta = -Q.conj().T @ np.linalg.solve(lam*np.eye(m)+Lm,Q)
    A = extended(np.linalg.inv(K),n,d,n)
    C = np.column_stack((-J,np.eye(n*m)))
    H = C.conj().T @ A @ C + block_diag(theta, P @ D / lam)
    close(H,H.conj().T)
    eig = np.sort(np.abs(np.linalg.eigvalsh(H)))
    rank = np.linalg.matrix_rank(M-Lm,tol=1.e-9)
    assert np.sum(eig<1.e-11)==m-rank
    assert np.sum(eig<1.e-10)==m-rank
    # The graph of the target compensation is fixed. Test lifts of
    # every control, including directions failing the challenge.
    W = np.linalg.solve(Q,lam*np.eye(m)+Lm)
    lift = np.vstack([W,J @ W-X @ P])
    close((H @ lift)[m:], P @ (Lm-M) / lam)
    close((H @ lift)[:m],0)
    eps = eig[m-1]
    scale = np.linalg.norm(np.linalg.inv(theta),2)
    a = np.sqrt(n+1)*scale*np.linalg.norm(Q,2)+np.linalg.norm(K,2)
    b = (n+1)*scale+np.linalg.norm(K,2)
    if eps*b < 1:
        upper = a*a*eps/(1-eps*b)
        assert np.linalg.norm(M-Lm,2)<=upper+1.e-8
        if overlap>0:
            assert np.linalg.norm(K-L,2)<=(2-overlap)/overlap*upper+1.e-8
    return m-rank, eps, b


def opposite(n):
    d = 2
    M = 1j*signs(range(n))+(n+1)*np.eye(n)
    a = np.array([1.,1j])/np.sqrt(2)
    R = np.outer(a,a.conj())
    K = np.kron(M,R)+np.kron(M.conj(),np.eye(d)-R)
    return K,np.kron(M,np.eye(d))


def scalar_response(K,n,d,t):
    P = np.vstack([np.eye(d)]*n)
    T = np.kron(np.diag(t),np.eye(d))
    return P.T @ T @ np.linalg.solve(np.eye(n*d)+K @ T,P)


def sample(rng,n):
    A = rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    return (A+A.conj().T)/n


if __name__ == "__main__":
    seed = np.random.default_rng(2071)
    count = 0
    for n in range(2,6):
        K,L = opposite(n)
        for _ in range(50):
            t = seed.uniform(-.05,.05,n)
            close(scalar_response(K,n,2,t),scalar_response(L,n,2,t))
        expected = 2*n
        assert trial(K,L,n,2,2.,0.)[0]==expected
        assert trial(K,L,n,2,2.,.5)[0]<expected
        assert trial(L,L,n,2,2.,.5)[0]==expected
        for d in range(1,4):
            m = n*d
            R = 2*np.eye(m)+sample(seed,m)
            A = sample(seed,m)
            for delta in [0.,1.e-5,.01,1.]:
                nullity, eps, b = trial(R+delta*A,R,n,d,4.,.42)
                if delta==0.:
                    assert nullity==m
                if delta<=1.e-5:
                    assert b*eps<1.
                count += 1
            # Interior at a pole. No use of its inverse in the proof.
            S = np.eye(m)
            S[0,0] = -4.
            assert trial(S,np.eye(m),n,d,4.,.42)[0]==m-1
    print("PASS 200 hidden reverse-order scalar matches, 4 orthogonal-label failures")
    print(f"PASS {count} arbitrary block comparisons and 12 singular interior responses")
