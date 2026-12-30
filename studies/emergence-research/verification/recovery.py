"""Independent numerical checks of RECOVERY.md and PRECISION.md.

The fitted lines use the overlaps alone. Finite restarts are an illustration
and do not certify the absence of any additional solutions.
"""
from fractions import Fraction
from itertools import combinations, product
from math import floor, pi, sqrt
import numpy as np
from numpy.linalg import norm, svd
from scipy.linalg import null_space
from scipy.optimize import least_squares, brentq

tau = 2*pi
a = sqrt(2)


def waves(x):
    return np.exp((tau*1j)*x)


def fit_lines(table):
    n = len(table)
    center = np.eye(n) - np.ones((n, n))/n
    lam, basis = np.linalg.eigh(center @ table @ center)
    assert lam.min() >= -1e-10
    W = np.column_stack((np.ones(n)/sqrt(n), basis[:, lam > 1e-10]))
    # Fix global phase by z[0] = 1. The rest is a complex linear combination.
    B = W @ null_space(W[0:1])
    d = B.shape[1]

    def wave(x):
        return 1 + B @ (x[:d] + 1j*x[d:])

    def residual(x):
        return abs(wave(x)[1:])**2 - 1

    def jacobian(x):
        z = wave(x)[1:]
        return 2*np.column_stack((z.real[:, None]*B[1:], z.imag[:, None]*B[1:]))

    rng = np.random.default_rng(20261229)
    lines = [np.ones(n, dtype=complex)]
    for _ in range(360):
        start = B.T @ (waves(rng.random(n))-1)
        fit = least_squares(residual, np.r_[start.real, start.imag],
                            jac=jacobian, method="lm", max_nfev=100, gtol=2e-14,
                            xtol=2e-14, ftol=2e-14)
        z = wave(fit.x)
        if norm(fit.fun) < 2e-11 and all(norm(z-h) > 1e-4 for h in lines):
            lines.append(z)
    assert len(lines) == W.shape[1], (len(lines), W.shape[1])
    Z = np.array(lines).T
    # Solve linear equations for the line masses from the measured Gram array.
    P = np.linalg.pinv(Z)
    weights = P @ table @ P.conj().T
    m = weights.diagonal().real
    assert min(m) > 0 and norm(weights-np.diag(m)) < 1e-8
    assert norm((Z*m) @ Z.conj().T-table) < 1e-8
    return Z, m


def candidates(block, bound, err):
    block = np.asarray(block).ravel()
    shifts = np.arange(-int(bound)-1, int(bound)+2)
    choices = [x+shifts[np.abs(x+shifts) <= bound+err] for x in block]
    p, q, r, s = np.ix_(*choices)
    passes = abs(p*s-q*r) <= 4*bound*err + 2*err**2
    return [np.array([choices[i][u] for i, u in enumerate(ix)]).reshape(2, 2)
            for ix in np.argwhere(passes)]


def lift(Z, bound, err):
    turn = np.angle(Z.T)/tau
    for rows in combinations(range(1, len(turn)), 2):
        # Exclude conjugate pairs. Other dependent pairs can be skipped as well.
        if norm(Z[:, rows[0]]-Z[:, rows[1]].conj()) < 1e-5:
            continue
        fits = candidates(turn[list(rows), 1:3], bound, err)
        if len(fits) == 1:
            break
    else:
        raise ValueError("No determining block")
    seed, = fits
    ratio = seed[1, 0]/seed[0, 0]
    dt = [0.]
    for x, y in turn[list(rows), 1:].T:
        possible = [x+k for k in range(-bound-1, bound+2)
                    if abs(x+k) <= bound+err and abs((x+k)*ratio) <= bound+err
                    and abs((y-(x+k)*ratio+0.5) % 1-0.5) < err*100]
        assert len(possible) == 1
        dt.extend(possible)
    dt = np.array(dt)
    freq = []
    for t in turn:
        possible = [(t[1]+k)/dt[1] for k in range(-bound-1, bound+2)
                    if np.max(abs((t[1]+k)/dt[1]*dt)) <= bound+err and
                    norm(waves(t)-waves((t[1]+k)/dt[1]*dt)) < err*1000]
        assert len(possible) == 1
        freq.extend(possible)
    return dt, np.array(freq)


def from_overlaps():
    # One qutrit with a nonuniform pure state, in cycles. No timing information
    # and no frequency list go into fit_lines. Only lift uses an external bound.
    t = np.random.default_rng(899).uniform(0, 4, 14)
    f = np.array([0., 1., a])
    p = np.array([.18, .35, .47])
    X = np.sqrt(p)*waves(np.outer(t, f))
    table = abs(X @ X.conj().T)**2
    Z, m = fit_lines(table)
    dt, freq = lift(Z, 6, 1e-10)
    s = dt[1]/(t[1]-t[0])
    time_error = norm(dt/s-(t-t[0]), ord=np.inf)
    gaps = (f[:, None]-f).ravel()
    gt, bins = np.unique(gaps, return_inverse=True)
    mass = np.bincount(bins, weights=np.outer(p, p).ravel())
    order = np.argsort(s*freq)
    freq_error = norm(s*freq[order]-gt, ord=np.inf)
    mass_error = norm(m[order]-mass, ord=np.inf)
    assert max(time_error, freq_error, mass_error) < 2e-8
    print(f"14 undated rays, recovered {len(m)} lines. Max errors in relative times, "
          f"frequencies, masses = {time_error:.2g}, {freq_error:.2g}, {mass_error:.2g}")
    # Check the finite tolerance screen on a rounded block.
    block = np.outer([1., a], [0.719307933, 1.371209571])
    rounded = np.round(block % 1, 8)
    fits = candidates(rounded, 2, 5.1e-9)
    assert len(fits) == 1 and np.max(abs(fits[0]-block)) < 5.1e-9
    print("Bounded anchor, B=2 and error 5.1e-9 turns. One lift survives.")


def sharp_step():
    # Differential in RECOVERY, section 4. Select a full-rank minor.
    b, c = .25, 1.
    roots = [brentq(lambda x: b*np.cos(x)+b*c*np.cos(2*x)+c*np.cos(3*x),
                    j*pi/3, (j+1)*pi/3) for j in range(3)]
    dates = np.r_[roots, -np.array(roots)]

    def jac(t, extra):
        out = 1+b*np.exp(1j*t)+c*np.exp(3j*t)
        assert np.max(abs(abs(out)**2-1-b*b-c*c)) < 2e-11
        F = np.exp(1j*np.outer(t, [1, 3]+extra))
        V = 2*F*out.conj()[:, None]
        return np.column_stack((V.real, V.imag, -np.ones(len(t))))

    J = jac(dates, [])
    indices = max(combinations(range(6), 5),
                  key=lambda k: abs(np.linalg.det(J[list(k)])))
    t = dates[list(indices)]
    singular = []
    for k in range(8):
        y = np.r_[t, t[0]+tau*np.arange(1, 2*k+1)]
        val = svd(jac(y, [(j+1)/(2*k+1) for j in range(k)]), compute_uv=False)[-1]
        singular.append(val)
    assert min(singular) > 1e-3
    print(f"Extra constant-population direction at 2D-1, D=3..10. "
          f"Smallest tested singular value = {min(singular):.5g}")
    # Use ordered integer pairs representing u*r+v to check the distances exactly.
    first = [(0,0), (0,1), (1,-2), (2,-2), (2,0), (3,-1)]
    second = [(0,0), (0,1), (1,2), (2,-1), (2,1), (3,-1)]
    def distances(ls):
        return sorted((c-u, d-v) for (u, v), (c, d) in combinations(ls, 2))
    gaps = distances(first)
    assert gaps == distances(second)
    assert len(set(gaps)) == len(set(6*u+v for u, v in gaps)) == 15
    assert first != second and first != [(3-u, -1-v) for u, v in reversed(second)]
    print("All 15 positive differences of the inequivalent six-level lists coincide.")


def det(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**k*h*det([r[:k]+r[k+1:] for r in rows[1:]])
               for k, h in enumerate(rows[0]))


def matrix(states):
    return states[:, :, None]*states[:, None, :].conj()


def common():
    ix = [(b+d, c+2*d) for b, c, d in product(range(2), repeat=3)]
    signed = [[Fraction(-1)**s*Fraction(2)**(e*t)
               for s, t in ((p, q), (q, 2*p), (q-p, 2*p-q)) for e in (1, -1)]
              for p, q in ix[:6]]
    assert det(signed) == Fraction(455625, 256)
    p, q = np.array(ix).T
    t, s = (p+q/a)/2, (-p+q/a)/2
    mass = np.array([1, 2, 3])/6
    positive = np.sqrt(mass)*waves(np.outer(t, [0, 1, a]))
    negative = np.sqrt(mass)*waves(np.outer(s, [0, 1, -a]))
    assert len(set(t)) == len(set(s)) == 8
    assert norm(positive-negative) < 1e-13
    assert norm(matrix(positive).mean(0)-np.diag(mass)) < 1e-14
    assert abs(mass @ waves(np.array([0., 0., 2*a])/(4*a))) < 1e-15
    assert list(np.argsort(t)) not in [list(np.argsort(s)), list(np.argsort(-s))]
    h = waves(np.outer(t, [1, a, a-1]))
    strength = svd(np.c_[h.real, h.imag], compute_uv=False)[-1]
    assert strength > 1
    print(f"Eight common rays. Exact minor at z=2 = {det(signed)}. "
          f"Actual phase matrix minimum singular value = {strength:.8f}")
    cosine = np.cos(tau*a)
    w = np.array([.5, -cosine, .5])/(1-cosine)
    k, m = np.array(list(product([-1, 0, 1], repeat=2))).T
    t9 = a*k+m
    s9 = t9-k
    mass9 = np.array([1, 1, 2])/4
    X = np.sqrt(mass9)*waves(np.outer(t9, [0, 1, a]))
    Y = np.sqrt(mass9)*waves(np.outer(s9, [0, 1, a+1]))
    assert norm(X-Y) < 1e-13
    assert norm(np.einsum("i,ijk->jk", np.kron(w, w), matrix(X))-np.diag(mass9)) < 1e-14
    return t


def pell(target, tol):
    lam = 1+a
    n = 0
    while lam**n <= 1/tol:
        n += 1
    p = floor(target/(lam**n))
    q = floor(a*p)
    for _ in range(n):
        p, q = p+q, 2*p+q
    # Avoid subtractive cancellation at large p.
    delta = (2*p*p-q*q)/(a*p+q) if p or q else 0.
    assert abs(p-target) <= 5/tol and abs(delta) < tol
    return p, delta


def correction(t):
    omega = np.array([1, a, a-1])
    mass = np.exp(-np.array([0., 1., a]))
    mass /= sum(mass)
    baseline = np.sqrt(mass)*waves(np.outer(t, [0, 1, a]))
    for eps in [1e-3, 1e-5, 1e-7]:
        # Reverse the original order. Times are in cycles of the first gap.
        target = (8-np.argsort(np.argsort(t)))*2000/eps
        p, delta = np.array([pell(y, eps/80) for y in target-t]).T
        states = baseline*waves(np.outer(delta, [0., 0., 1.]))
        phase = waves(np.outer(t, omega)+np.outer(delta, [0, 1, 1]))
        move = np.zeros(len(t))
        initial = norm(matrix(states).mean(0)-np.diag(mass))
        for _ in range(4):
            Z = phase*waves(np.outer(move, omega))
            diff = Z.mean(axis=0)
            J = 1j*tau*(Z*omega).T/len(t)
            move -= np.linalg.lstsq(np.vstack([J.real, J.imag]),
                                   np.r_[diff.real, diff.imag], rcond=None)[0]
        new = states*waves(np.outer(move, [0., 1., a]))
        drift = norm(matrix(new).mean(0)-np.diag(mass))
        error = norm(matrix(new)-matrix(baseline), axis=(1, 2)).max()
        assert initial > 1e-13 and drift < 1e-14 and error < eps
        assert np.all(np.argsort(t+p+move) == np.argsort(-t))
        assert np.max(abs(t+p+move-target)) <= 401/eps
        print(f"Reverse order, tolerance {eps:.1g}. Maximum state change {error:.3g}. "
              f"Mean residual {initial:.3g} -> {drift:.3g}")


if __name__ == "__main__":
    from_overlaps()
    sharp_step()
    correction(common())

