"""Independent matrix checks for the two depths and the delayed lower examples.

The only numerical inputs used by the interpolation are return probabilities,
known shorter amplitudes and the reference change of basis. Linear algebra is
floating point. The exact identifiability argument is in RETURN-QUADRATIC.md.
"""
from itertools import product
from math import sqrt
import numpy as np
from scipy.linalg import null_space
from return_test import Device, close


def adj(A):
    return A.conj().T


def dyad(x):
    return np.outer(x, x.conj())


def root(M):
    v, U = np.linalg.eigh(M)
    assert min(v) > 0
    return (U * np.sqrt(v)) @ adj(U)


def frame(n):
    eye = np.eye(n, dtype=complex)
    for x in eye:
        yield dyad(x)
    for i in range(n):
        for j in range(i):
            h = np.outer(eye[i], eye[j])
            yield h + adj(h)
            yield 1j * (h - adj(h))


def chain(m, T, real=False, uneven=False):
    """Return the physical model and the terminal coordinates in the proof."""
    k = m // 2
    j = k if m % 2 else k - 1
    L = len(T)
    n = 1 + 2*(j-1) + (L+1)
    d = n + (1 if m % 2 else 2)*L
    E = np.zeros(d)
    P = np.zeros((d,d), complex)
    eye = np.eye(d, dtype=complex)
    b = eye[0]
    for p in range(j-1):
        x, y = eye[1+2*p:3+2*p]
        E[1+2*p:3+2*p] = [-1,1] if real else [1,3]
        P += dyad((b+(x+y)/sqrt(2))/sqrt(2))
        b = (x-y)/sqrt(2)
    F = eye[n-L-1:n].T
    E[n-L-1:n] = np.arange(L+1) + (-L/2 if real else 1.)
    a = F @ (np.ones(L+1)/sqrt(L+1))
    P += dyad((b+a)/sqrt(2))
    # In the real case choose columns invariant under reflection-conjugation.
    if real:
        axes = []
        for i in range((L+1)//2):
            axes.extend([(F[:,i]+F[:,L-i])/sqrt(2), 1j*(F[:,i]-F[:,L-i])/sqrt(2)])
        if L % 2 == 0:
            axes.append(F[:,L//2])
        G = np.array(axes).T
    else:
        G = F
    K = G @ null_space((adj(G) @ a).real[None,:])
    close(adj(K) @ K, np.eye(L))
    close(adj(K) @ a, 0)
    A = eye[n:n+L].T
    E[n:n+L] = 2.1
    Z = np.eye(L)/2 + T
    if m % 2:
        R = K @ root(Z) + A @ root(np.eye(L)-Z)
    else:
        B = eye[n+L:].T
        E[n+L:] = 5.6
        if uneven:
            E[n+L:] = 5.6 + np.arange(L)
            E[-1] = 2.1
        W = A @ root(Z) + B @ root(np.eye(L)-Z)
        R = (K+W)/sqrt(2)
    P += R @ adj(R)
    return Device(E,P), K, n


def change_row(M, K, m, x):
    """Complex coefficients for Hermitian changes. Calls no perturbed model."""
    k = m//2
    a = x[-k:][::-1]
    b = x[:k]
    if m % 2:
        v = adj(K) @ M.w(a-x[k])
        w = adj(K) @ M.w(b-x[k])
        scale = 1
    else:
        v = adj(K) @ M.w(a[:-1]-a[-1])
        w = adj(K) @ M.w(b[:-1]-b[-1])
        s = b[-1]-a[-1]
        scale = (np.exp(-2.1j*s)-np.exp(-5.6j*s))/4
    return np.array([scale*np.vdot(v, T@w) for T in frame(K.shape[1])])


def signed(M,x,choices):
    v = M.g
    for t, outcome in zip(x,choices,strict=True):
        u = M.op(t) @ v
        v = u if outcome else v-u
    return v[0]


def missed(rng,m,L=4):
    M,K,_ = chain(m,np.zeros((L,L)))
    q = (L**2-1)//2
    trials = rng.uniform(-3,3,(q,m))
    A = np.array([change_row(M,K,m,x) for x in trials])
    N = null_space(np.vstack([A.real,A.imag]))
    assert N.shape[1] >= L**2-2*q
    v = N[:,0]
    T = sum(a*T for a,T in zip(v,frame(L),strict=True))
    scale = .31/np.linalg.norm(T,2)
    N,_,_ = chain(m,scale*T)
    close(M.E,N.E)
    close(M.P.trace(),N.P.trace())
    assert np.all(M.E[1:] > 0)
    for x in trials:
        for signs in product((False,True),repeat=m):
            close(signed(M,x,signs),signed(N,x,signs))
    for depth in range(m):
        for x in rng.normal(size=(32,depth)):
            close(M.z(x),N.z(x))
    rows = []
    err = 0
    for x in rng.uniform(-3,3,(160,m)):
        row = change_row(M,K,m,x)
        rows.append(row)
        delta = N.z(x)-M.z(x)
        close(delta, scale*row@v)
        err = max(err,abs(delta))
    B = np.array(rows)
    assert np.linalg.matrix_rank(np.vstack([B.real,B.imag]),tol=1.e-9) == L**2
    assert err>1.e-6
    assert abs(M.z([0,.1]).imag)>1.e-3
    print(f"PASS odd/even obstruction m={m} d={len(M.E)}. "
          f"All {q*2**m} tested signed amplitudes match. Hidden complex gap {err:.5g}.")


def recover(M,x,real):
    """Use lower amplitudes and just the stated probabilities at this length."""
    u,v = M.z(x[1:]),M.z(x[:-1])
    a = M.A(x)
    first = (a+abs(u)**2-M.B(x))/2
    if real:
        close([u.imag,v.imag],0)
        assert abs(u)>1.e-9
        r = first/u.real
        return r, sqrt(max(0.,a-r*r))
    last = (a+abs(v)**2-M.B(x[::-1]))/2
    rows = np.array([[u.real,u.imag],[v.real,v.imag]])
    assert abs(np.linalg.det(rows))>1.e-10
    z = np.linalg.solve(rows,[first,last])
    return z[0]+1j*z[1], None


def coords(v,real):
    return np.vstack([v.real,v.imag]) if real else v


def inn(x,y,real):
    z = adj(x)@y
    return z.real if real else z


def powers(Y,E,h,real):
    """Degree first, skip every column after its first dependence."""
    n,b = Y.shape
    basis = np.empty((n,0),complex)
    index, lengths = [], np.zeros(b,dtype=int)
    for q in range(2*n+1):
        step = False
        for j in range(b):
            if lengths[j]!=q:
                continue
            z = np.exp(-1j*q*h*E)*Y[:,j]
            new = np.column_stack((basis,z))
            if np.linalg.matrix_rank(coords(new,real),tol=1.e-9)>len(index):
                basis = new
                index.append((j,q))
                lengths[j]+=1
                step = True
        if not step:
            break
    close(sum(lengths),len(index))
    return basis,index,lengths


def orientations(candidates,ref,observed):
    """Check the generic extra A separates all surviving candidates up to sign."""
    count = 0
    for F in candidates:
        I = observed(F)
        if abs(I**2-observed(ref)**2)<1.e-10:
            assert min(np.max(abs(F-ref)),np.max(abs(F+ref)))<2.e-7
            count += 1
    assert count>=2
    return count


def even(rng, real, uneven):
    L = 3 if uneven else 2
    T = np.zeros((L,L))
    if not real:
        M0 = rng.normal(size=(L,L))+1j*rng.normal(size=(L,L))
        T = (M0+adj(M0))*.022
    M,_,n = chain(4,T,real,uneven)
    E = M.E[n:]
    h,tau = .746, .746*sqrt(2)
    # Prefix choices are independent, including when testing the same index.
    x,y = rng.uniform(-2,2,size=(2,L))
    def states(prefix):
        return np.array([M.w([t,0]) for t in prefix]).T
    V,R = states(x),states(y)
    X,Y = V[n:],R[n:]
    # Gram at lag zero from the known compression (2).
    G = inn(X,X,real)
    C = np.linalg.solve(G,inn(X,Y,real))
    close(X@C,Y)
    basis,idx,lengths = powers(Y,E,h,real)
    r,b = len(idx),len(x)
    if real:
        assert r==4*L
    elif uneven:
        assert sorted(lengths)==[1,2,2]
    else:
        assert r==2*L
    U = lambda t: np.diag(np.exp(-1j*t*E))
    AH,AT,imag = {},{},{}
    for j in range(b):
        AH[0,j] = inn(X,Y[:,j],real)
    tests = 0
    for j in range(b):
        for k in range(lengths[j]):
            for store,q,s in ((AH,k+1,(k+1)*h),(AT,k,k*h-tau)):
                vals,im = [],[]
                for i in range(b):
                    labels = [y[j]+s,s,0,x[i]]
                    val,ab = recover(M,labels,real)
                    tests += 2 if real else 3
                    below = np.vdot(V[:n,i],np.exp(-1j*s*M.E[:n])*R[:n,j])
                    if real:
                        close(below.imag,0)
                    vals.append(val-(below.real if real else below))
                    im.append(ab)
                store[q,j] = np.array(vals)
                close(store[q,j],inn(X,U(s)@Y[:,j],real),1.e-8)
                if real and store is AH:
                    imag[q,j] = np.array(im)
                    close(imag[q,j],abs((adj(X)@U(s)@Y[:,j]).imag),1.e-7)
    assert tests == (4 if real else 6)*b*r
    def dot(i,p,j,q):
        if p>q:
            return np.conj(dot(j,q,i,p))
        return (adj(C)@AH[q-p,j])[i]
    gram = np.array([[dot(i,p,j,q) for j,q in idx] for i,p in idx])
    cross = np.array([[dot(i,p,j,q+1) for j,q in idx] for i,p in idx])
    close(gram,inn(basis,basis,real))
    op = np.linalg.solve(gram,cross)
    close(basis@op,U(h)@basis,1.e-8)
    # The tau-shifted initial vectors from the second row of (4).
    mixed = np.array([AT[q,j].conj() for j,q in idx])
    tx = np.linalg.solve(gram,mixed)
    close(basis@tx,U(tau)@X,1.e-8)
    ty = tx@C
    ot = np.array([np.linalg.matrix_power(op,q)@ty[:,j] for j,q in idx]).T
    close(basis@ot,U(tau)@basis,1.e-8)
    for p,q in product(range(-3,4), repeat=2):
        close(basis@np.linalg.matrix_power(op,p)@np.linalg.matrix_power(ot,q),
              U(p*h+q*tau)@basis,1.e-7)
    if real:
        # Form every candidate alternating matrix consistent with the first
        # powers' entrywise absolute imaginary parts. Extra A uses fresh dates.
        unknown = [(i,q,j) for j in range(b) for q in range(1,lengths[j]) for i in range(b)]
        def candidates():
            for signs in product((1,-1),repeat=len(unknown)):
                obs = {key:sign*imag[key[1:]][key[0]]
                       for key,sign in zip(unknown,signs,strict=True)}
                F = np.zeros((r,r))
                for l,(i,p) in enumerate(idx):
                    for k,(j,q) in enumerate(idx):
                        if q<=p:
                            continue
                        F[l,k] = sum(C[a,i]*obs[a,q-p,j] for a in range(b))
                yield F-F.T
        v,w = (M.w(t)[n:] for t in rng.uniform(-3,3,size=(2,2)))
        coeff = np.linalg.lstsq(coords(basis,True),coords(np.column_stack([v,w]),True),
                                rcond=None)[0]
        close(basis@coeff,np.column_stack([v,w]))
        ref = (adj(basis)@basis).imag
        observed = lambda F: coeff[:,0]@F@coeff[:,1]
        close(observed(ref),np.vdot(v,w).imag)
        retained = orientations(candidates(),ref,observed)
        tests+=1
        print(f"PASS first nonreal at four. Extra A leaves {retained} of "
              f"{2**len(unknown)} sign patterns, one conjugate pair of forms.")
    print(f"PASS even reconstruction with {'real' if real else 'complex'} columns "
          f"{list(map(int,lengths))}, b={b}, r={r}, {tests} probabilities.")


def odd(rng,real):
    L=4
    S = rng.normal(size=(L,L))+1j*rng.normal(size=(L,L))
    M,K,_ = chain(3,(S+adj(S))*.03,real)
    x = rng.uniform(-5,5,size=L)
    V = np.array([M.w([t]) for t in x]).T
    CV = adj(K)@V
    assert np.linalg.matrix_rank(CV)==L
    if real:
        close(CV.imag,0)
    H = adj(V)@M.P@V
    clean = V-K@CV
    old = adj(clean)@M.P@clean
    if real:
        close(old.imag,0)
    given = np.diag([sqrt(M.A([t,0,t])) for t in x]).astype(complex)
    tests = L
    idx = []
    im = []
    for i in range(L):
        for j in range(i):
            val,ab = recover(M,[x[j],0,x[i]],real)
            given[i,j] = val
            given[j,i] = np.conj(val)
            idx.append((i,j))
            im.append(ab)
            tests += 2 if real else 3
    if real:
        close(given,H.real)
        def choices():
            for signs in product((1,-1),repeat=len(idx)):
                G = np.zeros_like(H.real)
                for (i,j),sgn,t in zip(idx,signs,im,strict=True):
                    G[i,j] = sgn*t
                yield G-G.T
        a,b = rng.uniform(-4,4,size=2)
        u,v = np.linalg.solve(CV,adj(K)@np.array([M.w([a]),M.w([b])]).T).T
        close([u.imag,v.imag],0)
        val = lambda F: u.real@F@v.real
        close(val(H.imag),M.z([b,0,a]).imag)
        orientations(choices(),H.imag,val)
        tests+=1
    else:
        close(given,H)
    inv = np.linalg.inv(CV)
    close(adj(inv)@(H-old)@inv,adj(K)@M.P@K,1.e-8)
    assert tests == (L*L+1 if real else L+3*L*(L-1)//2)
    print(f"PASS odd reconstruction for {'real' if real else 'complex'} earlier "
          f"words. c={L}, {tests} probabilities.")


if __name__=="__main__":
    rng=np.random.default_rng(81703)
    for m in range(3,7):
        missed(rng,m)
    for real,uneven in [(False,False),(False,True),(True,False)]:
        even(rng,real,uneven)
    odd(rng,False)
    odd(rng,True)

