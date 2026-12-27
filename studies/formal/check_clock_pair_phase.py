"""Two sites, two registers, one fixed sector of the hidden variables.

Build the interaction matrix from cell comparisons alone. Construct the
orientation vectors *after* finding the kernel. Examine its pure states
with ordinary complex matrix products.
"""
from itertools import product

import numpy as np
from scipy.sparse.csgraph import connected_components

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def close(a, b):
    np.testing.assert_allclose(a, b, rtol=0, atol=2e-12)


def flip(word, i):
    return tuple(a ^ (k == i) for k, a in enumerate(word))


bits = list(product(range(2), repeat=2))
pairs = list(product(bits, repeat=2))
eye = np.eye(len(pairs))
swap = eye[[pairs.index((y, x)) for x, y in pairs]]
cost = np.diag([int(sum(a != b for a, b in zip(x, y)) != 1) for x, y in pairs])
H = cost.copy().astype(float)
for i in range(2):
    compare = eye[[pairs.index((flip(x, i), flip(y, 1-i))) for x, y in pairs]]
    close(compare, compare.T)
    H += (eye-compare)/2
close(swap @ H, H @ swap)
values, vectors = np.linalg.eigh(H)
assert (values < 1e-12).sum() == 2 and values[2] > .99
valid = np.flatnonzero(np.diag(cost) == 0)
components, labels = connected_components(H[np.ix_(valid, valid)], directed=False)
assert components == 2
readout = np.array([int(x[1] == y[0]) for x, y in pairs])
assert len(set(zip(labels, readout[valid]))) == 2
basis = []
for b in (1, 0):
    a = np.zeros(len(pairs))
    a[valid[readout[valid] == b]] = .5
    basis.append(a)
forward, backward = basis
close(swap @ forward, backward)
close(np.array(basis).T @ basis, vectors[:, :2] @ vectors[:, :2].T)
Z = np.diag(readout-swap @ readout)
Y = -1j * Z @ swap
for A in Z, Y:
    close(A.conj().T, A)
    close(swap @ A @ swap, -A)
joint = np.kron(Z, Y)
both = np.kron(swap, swap)
close(both @ joint @ both, joint)
tie = np.diag([int(readout[i] == readout[j] and (swap @ readout)[i] == (swap @ readout)[j])
               for i, j in product(range(len(pairs)), repeat=2)])
close(both @ tie @ both, tie)


def density(p, phase=1j):
    f = np.sqrt(p)*forward + phase*np.sqrt(1-p)*backward
    close(H @ f, 0)
    return np.outer(f, f.conj())


def unlabelled(rho):
    return (rho + swap @ rho @ swap)/2


print("4 flags: two zero modes; all other eigenvalues at least 1")
print("p      ordered    same result    exchange signal")
for p in (0., .1, .2, .25, .5, .75, .8, .9, 1.):
    rho = density(p)
    joint_density = np.kron(rho, rho)
    close(np.trace(rho), 1)
    close(unlabelled(rho), unlabelled(density(1)))
    close(swap @ rho @ swap, density(1-p, -1j))
    block = rho.reshape(4, 4, 4, 4)
    close(block.trace(axis1=0, axis2=2), np.eye(4)/4)
    close(block.trace(axis1=1, axis2=3), np.eye(4)/4)
    measured = np.array([np.trace(np.diag(readout) @ rho),
                         np.trace(tie @ joint_density), np.trace(joint @ joint_density)])
    close(measured, [p, p**2+(1-p)**2, (2*p-1)*2*np.sqrt(p*(1-p))])
    a, b, c = np.where(abs(measured.real) < 1e-12, 0., measured.real)
    print(f"{p:4.2f}   {a:7.4f}   {b:12.4f}   {c:16.4f}")
