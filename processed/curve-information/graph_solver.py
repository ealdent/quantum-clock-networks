"""A numerical primal/dual check for Fidelity.md. Requires numpy and scipy.

solve(p, edges) accepts positive probabilities and (i,j,root_fidelity_floor)
triples with distinct labels, each pair once. Merge unit thresholds first.
Outputs are floating-point candidates, not interval certificates.
"""
import numpy as np
from scipy.optimize import minimize, least_squares


def entropy(g):
    w = np.linalg.eigvalsh(g)
    if w[0] < -1e-10:
        raise ValueError("negative spectrum")
    w = w[w > 0]
    return -w @ np.log(w)


def solve(p, edges, tol=2e-7):
    p = np.asarray(p, dtype=float)
    if p.ndim != 1 or not (np.all(p > 0) and abs(p.sum()-1) < 1e-12):
        raise ValueError("expected positive probabilities summing to one")
    p = p / p.sum()
    n = len(p)
    edges = list(edges)
    if (any(not (0 <= i < n and 0 <= j < n and i != j and 0 <= c < 1)
            for i,j,c in edges) or
            len({tuple(sorted((i,j))) for i,j,c in edges}) != len(edges)):
        raise ValueError("require distinct valid edges with c in [0,1)")
    i = np.array([a for a,b,c in edges], dtype=int)
    j = np.array([b for a,b,c in edges], dtype=int)
    threshold = np.array([c for a,b,c in edges])
    b = np.sqrt(p[i]*p[j])*threshold
    roots = np.sqrt(p)
    rank_one = np.outer(roots, roots)
    if n == 1:
        return dict(upper=0.,lower=0.,gap=0.,G=rank_one,K=np.zeros((1,1)))

    def value(z, details=False):
        # Set the last diagonal to zero to fix the scalar shift.
        K = np.diag(np.r_[z[:n-1], 0.])
        K[i,j] = K[j,i] = z[n-1:]
        eig,U = np.linalg.eigh(K)
        w = np.exp(eig-eig[-1])
        logZ = eig[-1]+np.log(w.sum())
        G = (U * (w/w.sum())) @ U.T
        upper = logZ - p @ K.diagonal() - 2*b@K[i,j]
        if details:
            return upper, G, K-np.eye(n)*logZ
        return upper, np.r_[(G.diagonal()-p)[:-1], 2*(G[i,j]-b)]

    x0 = np.r_[np.log(p[:-1]/p[-1]), np.zeros(len(i))]
    fit = minimize(value, x0, jac=True, method="L-BFGS-B",
                   bounds=[(None,None)]*(n-1)+[(0.,None)]*len(i),
                   options=dict(ftol=1e-15,gtol=1e-12,maxiter=4000,maxls=80))
    # Refine the constrained stationary equations if the objective has
    # stopped changing at machine precision before the overlaps converged.
    def projected(z):
        grad = value(z)[1]
        return np.r_[grad[:n-1], np.minimum(z[n-1:],grad[n-1:])]
    z = fit.x
    if np.linalg.norm(projected(z), np.inf)>1e-11:
        # The roots enforce nonnegative multipliers. Project tiny negative
        # residuals to zero before using the dual as a bound.
        alt = least_squares(projected,z,ftol=1e-13,xtol=1e-13,gtol=1e-14,
                            max_nfev=80).x
        alt[n-1:] = np.maximum(alt[n-1:],0.)
        if np.linalg.norm(projected(alt)) < np.linalg.norm(projected(z)):
            z = alt
    upper,G,K = value(z, True)
    if np.any(G.diagonal() <= 0):
        raise ArithmeticError("diagonal underflow")
    # Restore diagonal by positive congruence. Then mix with the all-equal code
    # just enough to meet every threshold. This preserves positive semidefiniteness.
    scale = roots/np.sqrt(G.diagonal())
    G *= np.outer(scale, scale)
    for a,d,floor in zip(i,j,b):
        if G[a,d] < floor:
            mix = (floor-G[a,d])/(rank_one[a,d]-G[a,d])
            G = (1-mix)*G+mix*rank_one
    lower = entropy(G)
    if (not np.isfinite(upper+lower) or lower > upper+1e-10 or
        np.any(G[i,j] < b-1e-12) or np.any(K[i,j] < -1e-12) or
        np.max(abs(G.diagonal()-p)) > 1e-12 or upper-lower > tol):
        raise ArithmeticError(f"unresolved gap {upper-lower}, {fit.message}")
    return dict(upper=upper,lower=lower,gap=upper-lower,G=G,K=K)


def test():
    if not __debug__:
        raise SystemExit("Enable assertions")
    rng = np.random.default_rng(72195)
    gaps = []
    def verify(p,edges,truth=None):
        out = solve(p,edges)
        gaps.append(out["gap"])
        if truth is not None:
            assert out["lower"]-1e-10 <= truth <= out["upper"]+1e-10
        return out

    # Independent closed forms for complete and cycle graphs.
    for n in [3,5,9,15]:
        for c in [.2,.83]:
            p = np.full(n, 1/n)
            w = np.r_[1+(n-1)*c, np.full(n-1,1-c)]/n
            verify(p,[(i,j,c) for i in range(n) for j in range(i)],-w@np.log(w))
            f = np.cos(2*np.pi*np.arange(n)/n)
            q = np.exp(c*f)
            q /= q.sum()
            verify(p,[(i,(i+1)%n,q@f) for i in range(n)],-q@np.log(q))
    # A triangle of actual overlaps where forcing equality loses information.
    out = verify([1/3]*3,[(0,1,2**-.5),(1,2,2**-.5),(0,2,0.)])
    assert out["G"][0,2] > 1e-4
    assert out["lower"] > entropy(np.array([[1,2**-.5,0],[2**-.5,1,2**-.5],[0,2**-.5,1]])/3)
    print("triangle optimum in nats (numerical)",out["lower"],out["upper"])
    # Mixed noncommuting ensembles, complete graph and every diagonal support.
    for n in [3,4,6,8]:
        for d in [2,4,7]:
            for r in (1,d):
                p = rng.uniform(.2,1,n)
                p /= p.sum()
                a = rng.normal(size=(n,d,r))+1j*rng.normal(size=(n,d,r))
                a /= np.linalg.norm(a,axis=(1,2),keepdims=True)
                rho = a @ a.conj().transpose(0,2,1)
                chi = entropy(np.einsum('i,ijk->jk',p,rho)) - p@np.array([entropy(m) for m in rho])
                edges = [(i,j,np.linalg.svd(a[i].conj().T@a[j],compute_uv=False).sum())
                         for i in range(n) for j in range(i)]
                assert verify(p,edges)["upper"] >= chi - 1e-10
    print(f"PASS {len(gaps)} graph comparisons incl. 24 random quantum ensembles, max numerical gap {max(gaps):.3g}")

if __name__ == "__main__":
    test()
