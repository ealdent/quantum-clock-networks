"""Finite section, prediction and sparse-test checks for one fixed source."""
import numpy as np
from scipy.linalg import block_diag

from distance import adj, gram, psd, unitary
from resonance import close


def tail(a, q, n):
    return 2*(1-a)*q**(2*n)/(a+(2-a)*q**(2*n))


def line(a, q, n):
    # n edges, including the aggregated boundary edge.
    j = np.arange(n+1)
    D = a+(2-a)*q**(2*j)
    d = q*D[:-1]/(2*D[1:])
    d = np.r_[(1-a)*(1-q*q)/(2*q), d[:-1]]
    f = np.r_[1., np.full(n-1, .5)]
    b = f*D[1:]/(q*D[:-1])
    b[-1] -= q*f[-1]
    weights = tail(a, q, j[:-1])
    p = np.r_[a, weights[:-1]-weights[1:], weights[-1]]
    return np.sqrt(d), np.sqrt(b), np.sqrt(p)


def path_checks():
    rng = np.random.default_rng(1093)
    tested = 0
    for q in [.12, .46, .86, .97]:
        t = (q+1/q)/2
        for a in [.025, .4, .88]:
            for n in [1, 2, 3, 5, 13, 25]:
                d, b, w = line(a,q,n)
                U = [unitary(rng,3) for _ in range(n)]
                frames = [np.eye(3)]
                Q = np.zeros((3*n,3*(n+1)),complex)
                for j, u in enumerate(U):
                    frames.append(u @ frames[-1])
                    Q[3*j:3*j+3,3*j:3*j+6] = np.hstack((d[j]*u,-b[j]*np.eye(3)))
                W = np.vstack([v*f for v,f in zip(w,frames)])
                close(gram(W),np.eye(3))
                close(Q@W,0.)
                dual = Q@adj(Q)
                band = np.linalg.eigvalsh(dual)
                assert min(band) >= t-1-2.e-12 and max(band) <= t+1+2.e-12
                A = t*np.eye(n)
                A[-1,-1] -= q*(1 if n == 1 else .5)
                for j in range(n-1):
                    A[j,j+1] = A[j+1,j] = -np.sqrt(.5) if j == 0 else -.5
                close(band, np.repeat(np.linalg.eigvalsh(A),3))
                T = t*np.eye(len(W))-gram(Q)
                # Use the actual Hermitian matrix to reconstruct every prefix.
                # Work with q**j times each polynomial for numerical stability.
                X = np.zeros_like(W)
                X[:3] = W[:3]
                Y = q*T@X
                for j in range(n):
                    h = (a+(2-a)*q**(2*j))/2
                    D = np.zeros_like(W)
                    D[:3*(j+1)] = W[:3*(j+1)]
                    close(X/h, D)
                    close(gram(W-D),tail(a,q,j)*np.eye(3))
                    X,Y = Y,2*q*T@Y-q*q*X
                if n >= 2:
                    # Append a dark ground state, mix w+d into every proper
                    # nonzero radius, verify the powers and the changed profile.
                    R = block_diag(T, t)
                    z = np.r_[W[:,0],1.]
                    w0 = np.r_[W[:,0],0.]
                    last = None
                    for j in range(n+1):
                        cut = np.zeros_like(R)
                        k = 3*(j+1)
                        cut[:k,:k] = np.eye(k)
                        if j:
                            e = z-cut@z
                            cut += np.outer(e,e.conj())/np.vdot(e,e)
                            close((np.eye(len(R))-cut)@R@last,0.)
                            p = 0. if j == n else tail(a,q,j)
                            close(np.linalg.norm(w0-cut@w0)**2,p/(1+p))
                        last = cut
                tested += 1
    print(f"PASS {tested} gated finite sections, full partner spectra, all cuts and dark controls")


def spectral_design(q, indices):
    m = 4*max(indices)
    while 2*q**(m+1) >= 1-q:
        m += 1
    angle = (np.arange(m+1)+.5)*np.pi/(m+1)
    F = np.cos(angle[:,None]*np.arange(m+1))
    weights = (1+2*(F[:,1:] @ q**np.arange(1,m+1)))/(m+1)
    close(weights@F,q**np.arange(m+1))
    assert min(weights) > 0
    feature = np.sum(F[:,2*indices]-q**(2*indices),axis=1)
    level = (1-q*q)**2/(16*len(indices))
    tilted = weights*(1+level*feature)
    assert min(tilted/weights) >= .5
    close(tilted.sum(),1.)
    return weights, tilted, F


def exterior(q,n):
    j = np.arange(n+1)
    return (q**(n-j)+q**(n+j))/2


def score(q,n,mu,F,C):
    v = exterior(q,n)
    X = np.sqrt(mu)[:,None]*F[:,:n+1]
    energy = 1/(v @ np.linalg.solve(gram(X),v))
    # QR in a basis that cancels the ground value before orthogonalizing.
    # This avoids a condition number of order q**(-n).
    zero = X[:,:n] - np.outer(X[:,n]/v[-1],v[:-1])
    Q = np.linalg.qr(zero)[0]
    residual = X[:,n] - Q@(Q.T@X[:,n])
    close(residual@residual/v[-1]**2, energy)
    # Stable verification on the visible range of direct floating point.
    if q**n > 2.e-5:
        raw = np.vstack((v/q**n,np.sqrt(C)*X))
        D = np.linalg.qr(raw)[0]
        w = np.zeros(len(raw))
        w[0] = 1
        p = np.linalg.norm(w-D@(D.T@w))**2
        close(p,C*q**(2*n)*energy/(1+C*q**(2*n)*energy))
    return (1+q**(2*n))*energy/2


def finite_checks():
    tested = 0
    for q in [.18,.48,.78,.93,.98]:
        for degrees in [[1],[1,3,17],[2,7,9,11,23,38],range(1,19),range(5,58,4)]:
            ix = np.array(degrees)
            weights, tilted, F = spectral_design(q,ix)
            bonus = (1-q*q)**3/(128*len(ix))
            base = [score(q,int(i),weights,F,2.) for i in ix]
            wins = [score(q,int(i),tilted,F,2.) for i in ix]
            close(base,1.)
            assert min(wins) >= 1+bonus-2.e-11
            assert min(wins) <= 1+3/(len(ix)*(1-q)**2)
            tested += len(wins)
    print(f"PASS {tested} simultaneous strict wins in 25 finite designs, odds and exterior norm")


def matrix_checks():
    rng = np.random.default_rng(823)
    tested = 0
    for q in [.45,.68,.88]:
        for dim in [2,3]:
            for rep in range(3):
                M = np.diag(rng.uniform(.09,.91,dim))
                I = np.eye(dim)
                t = (q+1/q)/2
                # Excited directions of A W; stationary directions are M.
                size = 25*dim+rep
                E = unitary(rng,size)[:,:dim] @ np.sqrt(M-M@M)
                theta = np.pi*(np.arange(size)+rng.uniform(.1,.9,size))/size
                W = np.vstack((I,0*E))
                AW = np.vstack((M,E))
                close(gram(AW),adj(W)@AW)
                d = np.diag(np.r_[np.full(dim,t),np.cos(theta)])
                kets = [AW]
                scores = []
                shifts = [np.vstack((np.exp(1j*k*theta)[:,None]*E,
                                     np.exp(-1j*k*theta)[:,None]*E))/np.sqrt(2)
                          for k in range(21)]
                rows, costs = [], []
                for m in range(20):
                    if m:
                        rows.append((1+q*q)*shifts[m]-q*(shifts[m-1]+shifts[m+1]))
                        basis = np.linalg.qr(np.hstack(rows))[0]
                        X = shifts[0]-basis@(adj(basis)@shifts[0])
                    else:
                        X = shifts[0]
                    h = gram(X)
                    if costs:
                        psd(costs[-1]-h)
                    costs.append(h)
                    delta = np.real(np.diag(adj(X)@shifts[m+1]-q**(m+1)*h))
                    high = np.maximum(delta,0.)
                    budget = np.diag(M-M@M)*np.real(np.diag(h))-q*(1-q)*high**2
                    if m:
                        assert min(old-budget-(1-q)**2*excess**2) > -3.e-10
                    old,excess = budget,high
                    if m%2 == 0:
                        continue
                    n = (m+1)//2
                    c = exterior(q,n)
                    # Independent Chebyshev recurrence for the actual clock.
                    kets.append(d@AW if n == 1 else 2*d@kets[-1]-kets[-2])
                    Z = np.hstack(kets)
                    full = np.linalg.qr(Z)[0]
                    late = W-full@(adj(full)@W)
                    N = gram(late)
                    # Exact excited minimization with a linear evaluation constraint.
                    D = np.kron(c,I)
                    G = np.linalg.inv(D@np.linalg.solve(gram(Z[dim:]),adj(D)))
                    y = q**(2*n)*np.linalg.inv(M)@G@np.linalg.inv(M)
                    close(N,np.linalg.solve(I+y,y))
                    assert np.linalg.norm(N@M-M@N) > 1.e-15
                    psd(q**(2*n)*G-M@N@M)
                    u = np.exp(2j*n*theta)
                    reflected = X+np.vstack((u[:,None]*X[size:],u.conj()[:,None]*X[:size]))
                    close(gram(reflected)/(1+q**(2*n))**2,G)
                    close(np.real(np.diag(G))*(1+q**(2*n))**2/2,
                          np.real(np.diag(h))*(1+q**(2*n))+delta)
                    # Actual errors in the state predicted at each preceding cut.
                    strength = ((1+q**(2*n))/(2*q**(2*n)) * np.diag(M)**2
                                * N.diagonal().real/(1-N.diagonal().real))
                    assert min(np.real(np.diag(G))*(1+q**(2*n))/2-strength) > -2.e-9
                    scores.append(strength)
                    tested += 1
                scores = np.array(scores)
                for k in range(1,11):
                    # Recompute the lagged fit for the most discrepant input column.
                    U = np.linalg.qr(np.hstack(kets[:k+1]))[0]
                    B = (q**k+q**(-k))/2*M+q**k*(I-M)
                    err = U@(adj(U)@W)@B-kets[k]
                    i = np.argmax(np.linalg.norm(err,axis=0))
                    residual = np.linalg.norm(err[:,i])
                    y = err[:,i]/residual
                    z = np.linalg.solve(M,y[:dim])
                    phase = np.exp(1j*k*theta)
                    lag = np.r_[phase*y[dim:],phase.conj()*y[dim:]]/np.sqrt(2)
                    row = lag - (shifts[0]+shifts[2*k])@z/(q**k+q**(-k))
                    basis = np.linalg.qr(np.column_stack([*rows[:2*k-1],row]))[0]
                    drop = np.linalg.norm(adj(basis)@shifts[0][:,i])
                    a0 = np.linalg.norm(E[:,i])
                    b0 = np.linalg.norm(E@z)
                    error = drop*(np.linalg.norm(y[dim:])+b0) + 2*q**k*a0*b0
                    assert residual <= error + 2.e-9
                    least = scores[k-1:,i].min()
                    assert ((11-k)*(1-q)**2*(least-a0*a0+drop*drop)
                            <= 3*a0*a0+2.e-9)
    print(f"PASS {tested} noncommuting compressions, paired and direct predictors, finite costs")


if __name__ == "__main__":
    path_checks()
    finite_checks()
    matrix_checks()
