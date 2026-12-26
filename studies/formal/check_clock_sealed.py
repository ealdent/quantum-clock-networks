"""Check the complete internal record and all six five-component marginals.

The two settings are dephased labels for this counterexample. Hence only
diagonal command blocks are needed. No event is discarded or conditioned away.
"""
from itertools import product

import numpy as np

from check_clock_pairing import dm, pinch, same


def check(m):
    labels = np.arange(m)
    options = np.arange(2*m)
    # In this calculation the axes are clock A, clock B, link A, link B.
    a, b, c, d = np.indices((m,)*4).reshape(4, -1)
    origin = (a == b)*(c == d)/m
    base = np.diag(abs(origin)**2)
    energy = a+b-c-d
    projector = dm((np.eye(m)/np.sqrt(m)).ravel())
    tests = [np.eye(m*m)-projector, projector]
    effects = [np.kron(x, y).reshape((m,)*8).transpose(0, 2, 1, 3, 4, 6, 5, 7)
               .reshape(m**4, m**4) for x, y in product(tests, repeat=2)]
    for effect in effects:
        same(pinch(effect, energy), effect)
    same(sum(effects), np.eye(m**4))
    prior = 1/(2*m)**2
    joint = np.zeros((2*m, 2*m, m**4, m**4), complex)
    double = np.empty((2*m, 2*m))
    for x, y in product(options, repeat=2):
        honest = dm(origin * np.exp(1j*np.pi*(x*a+y*b)/m))
        raw = pinch(honest, energy)
        joint[x, y] = prior*raw
        same(np.trace(joint[x, y]), prior)
        # Each gate acts on the clock and its entire link. The link
        # itself becomes the meter. This is the identity delivery.
        gate = np.exp(1j*np.pi*(x*(a-c)+y*(b-d))/m)
        after = dm(gate)*raw
        same(after, raw)
        answer = np.einsum("ij,vji->v", after, effects)
        same(answer, np.einsum("ij,vji->v", honest, effects))
        same(answer.sum(), 1)
        same(answer.reshape(2, 2).sum(axis=0)[1], 1/m**2)
        same(answer.reshape(2, 2).sum(axis=1)[1], 1/m**2)
        double[x, y] = answer[-1].real
        wave = np.exp(1j*np.pi*(x+y)*labels/m)
        same(double[x, y], abs(wave.sum())**2/m**4)
    # Subtract a genuine product. Tracing out either command amounts to
    # summing its blocks. The other four traces are ordinary matrix traces.
    difference = joint - prior*base
    for site in range(2):
        same(difference.sum(axis=site), 0)
    shaped = difference.reshape((2*m, 2*m)+(m,)*8)
    for site in range(4):
        same(shaped.trace(axis1=2+site, axis2=6+site), 0)
    # Only m^2 correlated basis labels are occupied in each block.
    take = np.flatnonzero(origin)
    active = difference[:, :, take, :][:, :, :, take]
    gap = np.abs(np.linalg.eigvalsh(active)).sum()/2
    same(gap, ((m-1)/m)**2)
    same(double[0, 0], 1/m**2)
    same(double[1, 1], 0)
    print(f"m={m}. All six reductions agree. Joint trace distance {gap:.8f}. "
          f"Double yes at shared labels 0 and 1 gives {double[0,0]:.8f} and 0.")


if __name__ == "__main__":
    for size in (2, 3, 4):
        check(size)
    print("116 setting pairs, each tested against all four local outcomes.")
