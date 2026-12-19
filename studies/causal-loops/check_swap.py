"""Independent small-dimensional checks of the paired swap obstruction.

Run with python check_swap.py (NumPy only).  The direct calculation contracts
Choi matrices with two identical density operators, without using a support
basis or the sum-of-squares identity.  It is compared with the latter computed
by partial trace and traceless projection.  We use trace-one process densities,
so divide out the maximally mixing Choi prefactors in the direct contraction.

A generic density here need not be a valid process.  Such samples test the
algebra.  The two-party ring samples are valid in one use.  Results above
one diagnose incompatible composition assumptions, not physical frequencies.
For two and three ports we also enumerate all signed ring words through twice
the port count and check when a covered word has zero charge at each port.
"""
import os
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"

from itertools import product
from math import prod

import numpy as np

A = 0.5
TOL = 2e-12
rng = np.random.default_rng(481113)


def check(condition, msg):
    if not condition:
        raise AssertionError(msg)


def swap(d):
    return np.eye(d*d).reshape(d, d, d, d).transpose(1, 0, 2, 3).reshape(d*d, d*d)


def unitary(d):
    return np.linalg.qr(rng.normal(size=(d, d)) + 1j*rng.normal(size=(d, d)))[0]


def channel(i, o):
    """Actual Choi matrix in order (I1, I2, O1, O2), then reposition wires."""
    j = (np.eye((i*o)**2) + A * np.kron(swap(i), swap(o)-np.eye(o*o)/o)) / o**2
    check(np.linalg.eigvalsh(j).min() >= -TOL, "Choi not positive")
    tr = j.reshape(i*i, o*o, i*i, o*o).trace(axis1=1, axis2=3)
    check(np.max(np.abs(tr-np.eye(i*i))) < TOL, "output trace")
    # Independent arbitrary collective frame changes on the input and output.
    u, v = unitary(i).conj(), unitary(o)
    g = np.kron(np.kron(u, u), np.kron(v, v))
    check(np.max(np.abs(g @ j - j @ g)) < TOL, "covariance")
    # J[(c,g),(a,e)] becomes a kernel with coordinates [(c,a),(g,e)].
    j = j.reshape((i, i, o, o)*2).transpose(0, 2, 4, 6, 1, 3, 5, 7)
    return o**2 * j.reshape((i*o)**2, (i*o)**2)


def direct(rho, dims, kernels):
    """Bilinear two-copy contraction. In particular do not conjugate rho."""
    if len(dims) == 2:
        x = rho.T.ravel()
        return x @ kernels[0] @ x
    p, q = prod(dims[:2]), prod(dims[2:])
    # rho[(a,b),(c,d)] becomes M[(c,a),(d,b)].
    m = rho.reshape(p, q, p, q).transpose(2, 0, 3, 1).reshape(p*p, q*q)
    return np.sum(m * (kernels[0] @ m @ kernels[1].T))


def project(rho, dims):
    """Trace out each omitted port, then remove scalar outputs at kept ports."""
    excess = 0.
    for keep in product((False, True), repeat=len(dims)//2):
        if not any(keep):
            continue
        shape = list(dims)
        x = rho.reshape(dims + dims)
        for j in reversed(range(len(dims))):
            if not keep[j//2]:
                x = x.trace(axis1=j, axis2=len(shape)+j)
                shape.pop(j)
        for j in range(1, len(shape), 2):
            d = shape[j]
            axes = (j, len(shape)+j)
            y = np.moveaxis(x, axes, (-2, -1))
            y = y - y.trace(axis1=-2, axis2=-1)[..., None, None]*np.eye(d)/d
            x = np.moveaxis(y, (-2, -1), axes)
        excess += A**sum(keep) * np.vdot(x, x).real
    return excess


def grouped_power(rho, k):
    """Regroup k two-port qubit processes by port and wire."""
    x = rho
    for _ in range(k-1):
        x = np.kron(x, rho)
    order = [4*r + w for w in range(4) for r in range(k)]
    order += [z + 4*k for z in order]
    return x.reshape((2,)*(8*k)).transpose(order).reshape(x.shape)


def ring(epsilon, closed):
    """Wire order IA, OA, IB, OB. Choi charge convention O minus I."""
    eye = np.eye(2)
    t = np.array([[0, 0], [1, 0]])
    x = np.kron(np.kron(eye, t), np.kron(t, eye))
    if closed:
        x += np.kron(np.kron(t, eye), np.kron(eye, t))
    rho = (np.eye(16) + epsilon * (x + x.T))/16
    check(np.linalg.eigvalsh(rho).min() > 0, "ring not full rank")
    charges = np.array(list(product((0, 1), repeat=4))) @ np.array([-3, 1, -1, 3])
    check(np.max(abs(rho*(charges[:, None]-charges))) < TOL, "stationarity")
    return rho


def threshold(gaps):
    """Count covered neutral words at each length (empty scalar word excluded)."""
    n = len(gaps)
    counts = []
    for k in range(1, 2*n+1):
        hits = 0
        for word in product(range(-n, n+1), repeat=k):
            if len({abs(t) for t in word if t}) != n:
                continue  # On a ring, coverage of a nonscalar word needs all edges.
            flux = [g*(word.count(j)-word.count(-j)) for j, g in enumerate(gaps, 1)]
            hits += int(len(set(flux)) == 1)
        counts.append(hits)
    check(not any(counts[:-1]) and counts[-1] > 0, "unexpected neutral threshold")
    print(f"gaps {gaps}: neutral covered words for 1..{2*n} copies = {counts}")


def main():
    error, samples = 0., 0
    for dims in [(2, 2), (2, 3), (3, 2), (2, 2, 2, 2), (2, 3, 3, 2),
                 (4, 4, 4, 4)]:
        kernels = [channel(*dims[j:j+2]) for j in range(0, len(dims), 2)]
        d = prod(dims)
        for r in (1, 3, d):
            z = rng.normal(size=(d, r)) + 1j*rng.normal(size=(d, r))
            rho = z @ z.conj().T
            rho /= rho.trace()
            err = abs(direct(rho, dims, kernels)-1-project(rho, dims))
            check(err < TOL, "direct Choi and projected purity disagree")
            error, samples = max(error, err), samples+1
    print(f"{samples} complex density tests; maximum error {error:.2e}")
    print("Choi positivity, trace preservation and collective covariance passed")
    eps = 0.4
    for closed in (False, True):
        for k in (1, 2):
            rho = grouped_power(ring(eps, closed), k)
            dims = (2**k,)*4
            kernel = channel(2**k, 2**k)
            delta = direct(rho, dims, [kernel, kernel])-1
            theory = 8*A**2 * eps**4 / 2**12 if closed and k == 2 else 0.
            check(abs(delta-theory) < TOL, "ring contraction")
            check(abs(project(rho, dims)-theory) < TOL, "ring projection")
            label = "closed" if closed else "open"
            print(f"{label} two-port ring, {2*k} copies: excess {delta:.9f}")
    threshold((3, 1))
    threshold((3, 1, 1))


if __name__ == "__main__":
    main()
