"""One-way commutator tests, starting from a labelled qubit in each block."""
import numpy as np

from resonance import close


def pauli(z):
    out = np.zeros(np.shape(z) + (2, 2), complex)
    out[..., 0, 1] = np.conj(z)
    out[..., 1, 0] = z
    return out


def physical(w, u, a, b, offsets):
    """The two traces fix the filter. Compute every signal from matrices."""
    rho = np.zeros((len(w), 2, 2))
    rho[:, 0, 0] = (1+u)/2
    rho[:, 1, 1] = (1-u)/2
    close(np.trace(rho, axis1=-2, axis2=-1), np.ones(len(w)))
    close(w.sum(), 1.)
    assert w.min() > 0 and np.min(np.linalg.eigvalsh(rho)) >= -1e-15
    gram = np.array([[np.trace(rho @ pauli(z) @ pauli(y), axis1=-2, axis2=-1)
                      for y in [1., 1j]] for z in [1., 1j]]).transpose(2, 0, 1)
    close(gram.real, np.broadcast_to(np.eye(2), gram.shape))
    R = gram.imag
    eig, mat = np.linalg.eigh(np.eye(2)+R@R)
    assert np.min(eig) > -1.e-13
    C = (mat*np.sqrt(np.maximum(0, eig))[:, None, :]) @ mat.transpose(0, 2, 1)
    T = C-R
    U = -T@T
    # Use the real filter reconstructed from Pauli probes.
    z = U[:, 0, 0]+1j*U[:, 1, 0]
    close(np.abs(z), np.ones(len(z)))
    A = pauli(z[None, :]**np.array(offsets)[:, None] * a)
    B = pauli(b)
    close(A@A, np.broadcast_to(np.eye(2), A.shape))
    close(B@B, np.broadcast_to(np.eye(2), B.shape))
    omega = np.trace(rho @ B @ A, axis1=-2, axis2=-1)
    return omega.imag @ w, omega.imag, z


def optimal(N, c=None):
    m = N+2
    if c is None:
        c = np.cos(np.pi/(2*m))
    j = np.arange(1, m)
    beta = j*np.pi/m
    theta = np.arccos(np.cos(beta)/c)
    w = np.sin(beta)**2/(m*c*c*np.sin(theta)**2)
    # The dual phase at each active frequency.
    fit = (-1.)**j*np.exp(1j*m*theta)
    p = np.where(theta <= np.pi/2, theta, theta-np.pi)
    tune = -np.exp(3j*p)
    return w, p, fit/tune


def exact():
    for N in [*range(30), 58, 108, 399]:
        w, p, b = optimal(N)
        c = np.cos(np.pi/(2*(N+2)))
        expected = 0.5 / c**(N+2)
        # Accept only the first N silent readings.
        total, detail, z = physical(w, np.sin(p), 1., b, range(-1, N))
        close(total, np.r_[expected, np.zeros(N)])
        if N >= 2:
            assert np.abs(detail[1]) @ w >= expected/2 - 1e-10
        # Check the vanishing second row and phase alignment independently.
        x, y = np.ones(len(w), complex), np.zeros(len(w), complex)
        s = np.sqrt(1-c*c)
        for _ in range(N+2):
            x, y = c*x+s*z*y, s*x-c*z*y
        close(y, np.zeros_like(y))
        close(x, -np.exp(3j*p)*b)
        rows = np.concatenate((np.cos(np.arange(N+1)[:, None]*np.angle(z)),
                               np.sin(np.arange(N+1)[:, None]*np.angle(z))), axis=1)
        assert np.linalg.matrix_rank(rows, tol=1e-8) == N+1
        # Conjugate blocks have equal real correlations. One of each pair suffices.
        keep = (N+2)//2
        folded = w[:keep].copy()*2
        if N % 2 == 0:
            folded[-1] /= 2
        close(physical(folded, np.sin(p[:keep]), 1., b[:keep], range(-1, N))[0], total)
        assert (np.max(abs(np.sin(p))) >= 1-1e-13) == (N % 2 == 0)
    # A strictly positive density can imitate the infinite optimum on a finite list.
    for M in [1, 2, 4, 5, 17, 41, 98]:
        u = (np.arange(M)+.25)*np.pi/M
        p = np.where(u < np.pi/2, u, u-np.pi)
        assert np.max(np.abs(np.sin(p))) < 1
        total, _, _ = physical(np.ones(M)/M, np.sin(p), 1., -np.exp(-3j*p), range(-1, 2*M-1))
        close(total, np.r_[.5, np.zeros(2*M-2), -.5])
    print("33 finite optima, conjugate folds, 7 faithful delayed returns")



def norm(z):
    return np.linalg.norm(z)


def stress():
    rng = np.random.default_rng(94711)
    for i in range(180):
        n = rng.integers(1, 20)
        N = rng.integers(2, 92)
        phi = rng.uniform(-1.565, 1.566, n)
        s = np.sin(phi)
        U = -np.exp(2j*phi)
        R = -1j*s
        a, b = rng.normal(size=(2, n))+1j*rng.normal(size=(2, n))
        a, b = a/norm(a), b/norm(b)
        X = U**np.arange(-1, N)[:, None] * a
        signal = (X * R @ b.conj()).real
        e = norm(signal[1:])
        alpha = abs(signal[0])
        assert (np.hypot(e, alpha)-e)**2 * (N+1) <= 2*n + 1.e-10
        p, q = [-np.vdot(v, R*U*v).real for v in [a, b]]
        assert (signal[0]-signal[2])**2 <= 4*p*q + 1.e-10
        assert norm(U**2*a-a)**2 <= 8*p + 1.e-10
        c = np.cos(np.pi/(2*N+4))**(N+2)
        assert c*alpha <= .5+np.sqrt((N+1)/4-c*c)*e + 1.e-10
        local = (b.conj()*R*a).real
        assert abs(signal[0]+signal[2]) <= 2*np.abs(local).sum()+1.e-10
        # Sequential trace expenditure, with the order of the test rows reversed.
        S = np.eye(2*n)
        r = e*np.hypot(e, alpha)
        Q = np.hypot(e, alpha)-e
        for row in X[:0:-1]:
            z = row*R
            w = S@np.r_[z.real,z.imag]
            change = np.outer(w,w)/(r+np.vdot(np.r_[z.real,z.imag],w))
            assert np.trace(change) >= Q**2-1.e-9
            S -= change
        assert min(np.linalg.eigvalsh(S)) >= -1.e-9
    print("180 irregular spectra, trace budgets, compatibility and noise")


def selection():
    # Close shifts folded into a single mode are genuinely hard to distinguish.
    # A non-flat input density forces the constructive filter to do real work.
    for L, delta, R, eps in [(5, .30, 39, 1.e-6), (10, .40, 13, 1.e-3),
                              (20, .10, 246, 1.e-12)]:
        n = L*R+2
        angle = np.pi*(np.arange(n)+.25)/n
        U = -np.exp(2j*angle)
        a = (1+.6*U)/np.sqrt(1.36*n)
        b = np.ones(n)/np.sqrt(n)
        response = np.vdot(b,a).real
        budget = eps*((1+delta)**R-1)
        assert (1-delta**2)**(R/2)+budget < response
        assert np.max(abs(np.fft.ifft(a)[1:-1]))*np.sqrt(n) < eps
        G = U**np.arange(1,L+1)[:,None]
        x = a.copy()
        for step_id in range(R):
            g = np.real(G@np.abs(x)**2)/norm(x)**2
            k = np.argmax(abs(g))
            if abs(g[k]) <= delta:
                break
            x *= 1-np.sign(g[k])*delta*G[k]
        assert 0 < step_id < R
        assert max(abs(g)) <= delta
        assert np.vdot(b,x).real/norm(x) >= response-budget-1.e-9
    print("3 short filter recoveries, including 21 readings from 4,920 moments")


if __name__ == "__main__":
    exact()
    stress()
    selection()
