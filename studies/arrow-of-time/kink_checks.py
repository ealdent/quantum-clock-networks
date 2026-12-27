"""Finite checks for sections 12–15. Run with Python 3 + NumPy + SciPy.

Bit 0 is the first site. Use J=1, q=2. The parent matrix is built in
physical variables separately from the gauge-reduced one. Tests of the
full parent are restricted to N<=7, with parity blocks through N=9.
"""
import os
for var in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[var] = "1"
import numpy as np
from numpy.linalg import norm
from scipy import sparse
from scipy.integrate import quad
from scipy.linalg import eigh
from scipy.special import xlogy

def close(a, b, atol=3e-10):
    np.testing.assert_allclose(a, b, rtol=0, atol=atol)

def bit_signs(x, n):
    return 1 - 2 * ((x[:, None] >> np.arange(n)) & 1)

def shift(x, n):
    return ((x * 2) & ((1 << n) - 1)) | (1 - (x >> (n - 1)))

def clock_indices(n):
    t, c = 0, []
    for _ in range(2*n):
        c.append(t)
        t = shift(t, n)
    assert t == 0 and len(set(c)) == 2*n
    return np.array(c)

def clock_bonds(c, n):
    z = bit_signs(c, n)
    b = z * np.roll(z, -1, axis=1)
    b[:, -1] *= -1
    return b

def ising(n, g):
    x = np.arange(1 << n)
    z = bit_signs(x, n)
    F = -np.diag((z * np.roll(z, -1, axis=1)).sum(axis=1)).astype(float)
    for i in range(n):
        F[x, x ^ (1 << i)] -= g
    h = x.size//2
    # Z-basis parity pairs are computational complements.
    blocks = [eigh(F[:h, :h] + p * F[:h, :h-1:-1],
                   subset_by_index=[0, 1]) for p in (1, -1)]
    (even, ev), (odd, ov) = blocks
    e = np.r_[ev[:,0], ev[::-1,0]] / np.sqrt(2)
    o = np.r_[ov[:,0], -ov[::-1,0]] / np.sqrt(2)
    e *= np.sign(e[0])
    m = z.mean(axis=1)
    o *= np.sign(e @ (m*o))
    close(F@e, even[0]*e)
    close(F@o, odd[0]*o)
    return F, e, o, m, even, odd

def full_parent(n, g, F, e, E):
    d = 1 << n
    a = np.arange(d*d)
    c, s = a//d, a%d
    b = clock_bonds(c, n)
    w = bit_signs(c ^ s, n)
    h = (b < 0).sum(axis=1)-1
    diag = h - (w*np.roll(w, -1, axis=1)).sum(axis=1)
    I = sparse.identity(d)
    C = sparse.diags(h[::d], dtype=float)
    H = sparse.diags(diag, dtype=float)
    for i in range(n):
        j = 1 << i
        active = (b[:,i] != b[:,i-1]).astype(float)
        # data field and wall propagation in physical basis
        H += sparse.csr_matrix((-g*np.ones(d*d),(a,a^j)),shape=H.shape)
        H += sparse.diags(active)
        H -= sparse.csr_matrix((active,(a,a^j^(j*d))),shape=H.shape)
        # independent clock in the reduced basis
        C += sparse.diags(active[::d])
        x = np.arange(d)
        C -= sparse.csr_matrix((active[::d],(x,x^j)),shape=C.shape)
    H = H.tocsr()
    u = c*d+(c^s)
    residual = H[u][:,u] - (sparse.kron(C,I)+sparse.kron(I,F))
    assert abs(residual).max() < 1e-10
    step = shift(c,n)*d+shift(s,n)
    assert abs(H[step][:,step]-H).max() < 1e-10
    t = clock_indices(n)
    lap = C.tocsr()[t][:,t].toarray()
    A = np.eye(2*n)
    close(lap, 2*A-np.roll(A,1,axis=0)-np.roll(A,-1,axis=0))
    close(np.sort(t), np.flatnonzero(h[::d] == 0))
    psi = np.zeros((d,d))
    psi[t] = e[t[:,None] ^ np.arange(d)] / np.sqrt(2*n)
    close(H@psi.ravel(), E*psi.ravel())
    close(np.sum(psi[t]**2,axis=1), 1/(2*n))
    print(f"full parent N={n}  dimension={d*d}  gauge error={abs(residual).max():.2g}")

def entropy(p):
    return -xlogy(p, p).sum()/np.log(2)

def check_history(n, seed, slope):
    x = np.arange(1 << n)
    t = clock_indices(n)
    hist = seed[t[:,None]^x]
    close(hist[:-1], hist[1:,shift(x,n)])
    close(hist[-1], hist[0,shift(x,n)])
    rev = np.array([int(f'{a:0{n}b}'[::-1], 2) for a in x])
    times = np.arange(2*n)
    close(hist[(-times)%(2*n)][:,rev], hist)
    close(hist[(n-times)%(2*n)][:,rev], hist[:,::-1])
    # Apply the two logarithms, each to its own factor.
    k = times * (np.pi/n)
    Lc = -np.fft.fft(k[:,None]*np.fft.ifft(hist,axis=0),axis=0)
    cols = [x]
    inv = np.argsort(shift(x,n))
    for _ in range(1,2*n):
        cols.append(inv[cols[-1]])
    powers = hist[:,np.stack(cols)]  # (time, power of T, data index)
    Ld = (np.fft.ifft(powers,axis=1)*k[None,:,None]).sum(axis=1)
    close(Lc + Ld, 0)
    ones = (bit_signs(x,n) < 0).sum(axis=1)
    # For small instances, enumerate the full (q+1)^N reduced spectrum
    # by constructing every Schmidt coefficient in the physical rails.
    if n <= 5:
        words = np.arange(3**n)[:,None] // (3**np.arange(n)) % 3
        logical = (words>0) @ (2**np.arange(n))
        mult = 2.**ones[logical]
        ent = [entropy(v[logical]**2/mult) for v in hist]
    else:
        ent = [entropy(v**2)+v**2 @ ones for v in hist]
    close(np.diff(ent+[ent[0]]), np.r_[np.full(n,slope), np.full(n,-slope)])

def form_factor(n, r):
    angles = np.arange(2*n) * (np.pi/n)
    eps = np.sqrt((1-r)**2 + 4*r*np.sin(angles/2)**2)
    signs = np.tile([1.,-1.],n)
    log_xi = -signs @ np.log(eps[:,None]+eps) @ signs / 4.
    assert log_xi > -1e-11
    return (1-r*r)**0.125 * np.exp(log_xi/2)

def split(n,r):
    integral = quad(lambda u: u**(n-1.5)*np.sqrt((1-u)*(1-r*r*u)) /
                    (1-(r*u)**(2*n)), 0, 1, epsabs=1e-13, epsrel=1e-13)[0]
    return r**n * (4*n/np.pi) * integral

def record_checks(n, e, m):
    """Check binary record converse and one-step continuity for a small cyclic table."""
    alphabet = 1 << n
    y = np.arange(alphabet)
    k = (bit_signs(y, n) < 0).sum(axis=1)
    plus = 2 * e**2 * (m>0)
    mu = np.abs(m) @ (e*e)
    masks = plus[clock_indices(n)[:,None]^y]
    close(masks[0], plus)
    close(masks[n], 2*e**2*(m<0))
    close((masks[n]-masks[0])@k, n*mu)
    # Four messages, two randomizer values, average over all cyclic shifts.
    table = np.random.default_rng(2026+n).integers(alphabet, size=(4,2))
    words = np.stack([((table<<j)|(table>>(n-j))) % alphabet for j in range(n)],axis=-1)
    def H(sample):
        return entropy(np.bincount(sample.ravel())/sample.size)
    def info(mask):
        restricted = words & mask
        return H(restricted)-np.mean([H(row) for row in restricted])
    I = np.array([info(mask) for mask in y])
    f = k-I
    for j in range(n):
        assert min(f[y | (1<<j)]-f) >= -1e-12
    profile = masks@I
    assert max(abs(np.diff(profile))) <= 1+1e-12
    assert profile[n]-profile[0] <= n*mu+1e-12
    assert (masks[n]-masks[0])@f >= -1e-12
    print(f"binary records N={n}  endpoint gain={profile[n]-profile[0]:.6f}  limit={n*mu:.6f}")

def run():
    count = 0
    print("N  g/J    gap/J      doublet   mean|M|   variance  wrong sign")
    for n in (3,5,7,9):
        previous = 1.
        for g in (.18,.55,.9,.99,1.,1.2,2.):
            F,e,o,m,even,odd = ising(n,g)
            if g == .55 and n <= 7:
                full_parent(n, g, F, e, even[0])
                record_checks(n,e,m)
            delta = odd[0] - even[0]
            assert delta > 0
            a = e @ (m*o)
            majority = np.abs(m) @ (e*e)
            plus = (e+o)/np.sqrt(2)
            post = np.sqrt(2)*e*(m>0)
            var = ((m-a)*plus) @ ((m-a)*plus)
            wrong = norm(plus[m<0])**2
            close(norm(plus-post)**2, 2*wrong)
            m2 = (m*e) @ (m*e)
            assert m2 <= previous + 1e-10
            previous = m2
            if g<1:
                close(a, form_factor(n,g))
                close(delta, split(n,g))
                G = 4*(1-g)
                assert min(odd[1]-odd[0], even[1]-even[0]) >= G - 1e-10
                assert var <= (2*g/n+delta/2)/G + 1e-10
                assert wrong*a*a <= var + 1e-10
                assert m2 <= a*a + 2*g/(n*G) + 1e-10
            for seed,slope in ((e,0.), (plus,a), (plus[::-1],-a), (post,majority)):
                check_history(n, seed, slope)
                count += 1
            print(f"{n}  {g:4.2f}  {delta:9.3g}  {a:8.6f}  {majority:8.6f}  {var:8.6f}  {wrong:8.6f}")
    print(f"PASS for {count} histories, 16 ordered-phase form factors and splittings, 3 full parents.")

if __name__ == '__main__':
    run()
