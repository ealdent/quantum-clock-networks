"""Direct matrix check of the stationary realization. The outside keeps a residue.
The accessible link stores the remaining energy and receives the full operation.
"""
from itertools import product

import numpy as np
from check_clock_pairing import dm, pinch, same, state


def check(m, h, p, e, start, meter):
    q = h-p
    # Include a carrier address for each different clock energy, including unused levels.
    levels, memory = np.unique(h, return_inverse=True)
    label = levels % m
    link = label-levels
    outside = -np.arange(m)
    retained = np.add.outer(link, outside).ravel()
    ptr = memory*m + label[memory]
    same(h + retained[ptr], 0)
    # A finite label separates unused combinations even at equal energy.
    unused = np.ones(len(retained), bool)
    unused[ptr] = False
    flags = np.where(unused, np.arange(len(retained)), -1)
    tags = [(energy-b, flags[j]) for j, energy in enumerate(retained) for b in e]
    env, indices = np.unique(tags, axis=0, return_inverse=True)
    tags = indices.reshape(len(retained), len(e))
    v = np.zeros((len(retained), len(e), len(env), meter.shape[1]), complex)
    for j, b in product(range(len(retained)), range(len(e))):
        v[j, b, tags[j, b], :] = meter[b]
    j, b, y, _ = np.where(v != 0)
    same(retained[j], e[b]+env[y, 0])
    a = v.reshape(len(retained), -1)
    same(a @ a.conj().T, np.eye(len(retained)))
    total = np.add.outer(h, e).ravel()
    phase = 2j*np.pi/m
    state(start @ start.conj().T)
    state(meter @ meter.conj().T)
    for i, j in product(range(m), repeat=2):
        # Only the accessible arm gets the first command before the emission.
        applied = np.exp(phase*i*link[memory])
        waves = (applied[:, None]*start)[:, None, None, None, :] * v[ptr, :, :, :, None]
        u = np.exp(phase*(i*p+j*q))
        delivered = (u[:, None, None, None, None]*waves).reshape(len(total), -1)
        actual = delivered @ delivered.conj().T
        target = np.kron(dm(u)*(start @ start.conj().T), meter @ meter.conj().T)
        same(actual, pinch(target, total))
    return m*m


def main():
    rng = np.random.default_rng(19823)
    def mixed(n):
        z = rng.normal(size=(n, 3))+1j*rng.normal(size=(n, 3))
        return z/np.linalg.norm(z)
    count = 0
    for m in range(2, 9):
        h = np.array([-5, 0, 0, 2, 5, 2*m+3])
        count += check(m, h, np.arange(len(h))/3, np.array([-2, -1, 0, 0, 1]),
                       mixed(len(h)), mixed(5))
    print(f"Checked {count} settings with mixed sources, degeneracies and both signs of energy.")
    count = 0
    # On the support of n Bell pairs the total energy in units of the pair gap
    # is the Hamming weight. Each site supplies half of that energy.
    for m, n in [(2, 3), (3, 4), (4, 3), (8, 2)]:
        h = np.array([i.bit_count() for i in range(2**n)])
        v = np.ones((len(h), 1))/np.sqrt(len(h))
        count += check(m, h, h/2, h, v, v)
    print(f"Checked {count} more settings on the occupied sectors of 2 to 4 Bell pairs per source.")
    print("Each complete channel is isometric and energy conserving. All outputs equal the common energy average.")


if __name__ == "__main__":
    main()
