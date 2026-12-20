"""Cross-check the quadratic-phase lab against the windowed amplitudes.

The direct calculation evaluates the two independent r-mode input ensembles.
The scalar calculation uses only the separation between filter coefficients.
Actual detuning and an extra static phase are separate controls.
"""
from math import ceil, cos, floor, pi, sin, sqrt

import numpy as np

from check_clock_band import close, formula, weights


def wave(n, x):
    """Squared modulus of the mean of n phases with step 2x."""
    a = x - pi * round(x / pi)
    return 1.0 if a == 0 else (sin(n * a) / (n * sin(a))) ** 2


def separated(d, r, beta):
    p = weights(d, r)
    n = d - 2 * r
    out = np.zeros(2)
    for k in range(2 * r + 1):
        c = sum(p[j] * p[j - k] * cos(2 * beta * k * (2 * j - k - 2 * r))
                for j in range(k, 2 * r + 1))
        mass = c * wave(r, pi * k / d) * wave(n, beta * k)
        out += (1 if k == 0 else 2) * mass * np.array([1, (-1) ** k])
    return out * (n / d) ** 2


def windows(d, r, beta=0., *, eps=0., t=0.):
    """Both true signs, both answers, no postselection. Omit only a global
    phase per window from the nominal t rotation, which cancels exactly."""
    i = np.arange(d)
    shape = i * (d - 1 - i)
    error = eps * shape / shape.max()
    assert error[0] == error[-1] == 0 and max(abs(error)) <= eps + 1e-14
    assert np.all(np.diff(i + error) > 0)
    modes = np.exp(2j * pi / d * np.outer(np.arange(r), i))
    first = modes * np.exp(1j * (error * t + beta * i**2))
    j = np.arange(2 * r + 1)
    positions = np.add.outer(np.arange(d - 2 * r), j)
    left = first[:, positions[:, ::-1]].reshape(-1, len(j))
    p = weights(d, r)
    result = []
    for f in (1, -1):
        second = first * np.exp(1j * f * pi / 2 * (i + error))
        right = second[:, positions].reshape(-1, len(j))
        probs = []
        for report in (f, -f):
            amplitudes = (left * (p * np.exp(-1j * report * pi / 2 * j))) @ right.T
            probs.append((abs(amplitudes)**2).sum() / (d * r)**2)
        result.append(probs)
    result = np.array(result)
    assert result.min() >= 0 and result.sum(axis=1).max() <= 1 + 1e-12
    return result


def centered_clock(eps):
    """All 16 labels in the occupied shell, including every wrong outcome."""
    d, r, m = 48, 3, 16
    j = np.arange(d)
    v = j * (d - 1 - j)
    times = (2 * np.arange(m) + 1 - m) * pi / m
    levels = j + eps * v / v.max()
    base = np.exp(2j * pi / d * np.outer(j, np.arange(r))) / sqrt(d)
    ideal = np.exp(1j * np.outer(times, j))[:, :, None] * base
    actual = np.exp(1j * np.outer(times, levels))[:, :, None] * base
    full = ideal.transpose(1, 0, 2).reshape(d, d)
    close(full.conj().T @ full, np.eye(d))
    # Sum probabilities on all the other subspaces to avoid 1 - p cancellation.
    table = abs(full.conj().T @ actual)**2 / r
    confusion = table.reshape(m, m, r, r).sum(axis=(2, 3))
    close(confusion.sum(axis=1), 1)
    mask = ~np.eye(m, dtype=bool)
    error = (mask * confusion).sum(axis=1)
    bound = np.var(levels - j) * times**2
    assert np.all(error <= bound + 1e-14)
    assert (np.all(error > 0) if eps else error.max() < 1e-25)
    # Independently check the inverse reader and the overlap bounds.
    states = actual @ actual.conj().transpose(0, 2, 1) / r
    supports = r * states
    gram = np.einsum('ijk,lkj->il', states, states).real
    overlap = (mask * gram).sum()
    a = supports.sum(axis=0)
    f = 2 * np.linalg.inv(np.eye(d) + a)
    reader = f @ supports @ f
    idle = np.eye(d) - reader.sum(axis=0)
    close(idle, (np.eye(d) - f) @ (np.eye(d) - f))
    reader[0] += idle
    close(reader.sum(axis=0), np.eye(d))
    assert np.linalg.eigvalsh(reader).min() > -1e-13
    report = np.einsum('ijk,lkj->il', states, reader).real
    close(report.sum(axis=1), 1)
    wrong = (mask * report).sum(axis=1)
    assert np.all(wrong <= r * (gram * mask).sum(axis=1) + 1e-13)
    for candidate in (error, wrong):
        assert r * overlap <= 2 * m * candidate.sum() + 1e-12
    # Hidden-origin exchange guarantee at the fixed delay pi/m.
    rho = base @ base.conj().T / r
    angle = np.subtract.outer(levels, levels) * pi / m
    exchange = (1 + (abs(np.sin(angle)) * abs(rho)**2).sum()) / 2
    regular = .5 + 1 / (2 * d * np.tan(pi / (2 * m)))
    assert regular - (regular - .5) * (eps * pi / m)**2 / 2 - 1e-14 <= exchange
    assert (exchange < regular if eps else abs(exchange - regular) < 1e-14)
    if eps == .001:
        assert error.max() < 837749 / 1e12 and error.mean() < 316483 / 1e12
        assert 605762189498 / 1e12 <= exchange < 605762191539 / 1e12
    print(f"dates eps={eps:.4f} max_ppm={1e6*error.max():.6f} "
          f"mean_ppm={1e6*error.mean():.6f} inverse_ppm={(1e6*wrong.mean() if eps else 0.):.6f} "
          f"exchange={exchange:.12f}")
    print("  ppm by label", " ".join(f"{1e6*x:.6f}" for x in error))


def horizon():
    print("Calibrated date errors and fixed-delay direction score, d=48 r=3")
    for eps in (0., .0001, .001, .01):
        centered_clock(eps)
        for origin in ("near", "late") if eps else ("near",):
            center = 0. if origin == "near" else .173 * 552 / eps
            for offset in (-10, 0, 10):
                values = windows(48, 3, eps=eps, t=center + offset)
                print(f"origin eps={eps:.4f} {origin} {offset:+d}",
                      " ".join(f"{x:.11f}" for x in values.flat))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this experiment")
    print("Shared quadratic phase, beta = 0.173, two preparations")
    for d, r in ((4, 1), (8, 2), (12, 3), (48, 3), (64, 7), (100, 10)):
        close(separated(d, r, 0), [formula(d, r), 0])
        for beta in (.001, .031, .173):
            right, wrong = separated(d, r, beta)
            close(windows(d, r, beta), [[right, wrong]] * 2)
        print(f"d={d:3}, r={r:2}, right={right:.9f}, silent={1-right-wrong:.9f}, "
              f"wrong={wrong:.9f}")
    print("Quadratic energy shift with both endpoints fixed, d=48, r=3")
    d, r, horizon = 48, 3, 10
    rate = formula(d, r)
    static = separated(d, r, -.173)
    for eps in (.01, .001, .0001):
        delta = eps * (2 * horizon + pi / 2)
        low = max(0., sqrt(rate)*cos(delta) - sqrt(1-rate)*sin(delta))**2
        high = sin(delta)**2
        for t in np.linspace(-horizon, horizon, 21):
            probs = windows(d, r, eps=eps, t=t)
            assert probs[:, 0].min() >= low - 1e-12
            assert probs[:, 1].max() <= high + 1e-12
        # At this origin the phase from the detuning agrees with the static
        # test up to a linear phase. Only the second port's delay differs.
        late = .173 * ((d-1)**2 // 4) / eps
        later = windows(d, r, eps=eps, t=late)
        assert np.max(abs(later - static)) <= sin(eps * pi/2) + 1e-12
        assert later[:, 1].min() > .16
        print(f"eps={eps:.4f}, |t|<=10: right >= {floor(low*1e8)/1e8:.8f}, "
              f"wrong <= {ceil(high*1e8)/1e8:.8f}; "
              f"t={late:.1f}: wrong = {later[0, 1]:.8f}, {later[1, 1]:.8f}")


if __name__ == "__main__":
    main()
    horizon()
