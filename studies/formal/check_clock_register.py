"""Distinguishable ticks in a stationary pair of clock registers.

Check the modes on physical rings and then use their exact tensor-product
coordinates. The bank calculations use the full two-level product space
through eight slots. For larger runs use the specified prefix vectors.
"""
from math import pi

import numpy as np

from check_clock_resonance import physical, eigenstates
from check_clock_memory import close


def find_levels(n, q):
    H, loc, _ = physical(n, q)
    waves, _, _, delta, _ = eigenstates(n, q, H, loc)
    g, u, v = waves.T
    h = (u+v)/np.sqrt(2)
    M = np.column_stack([g, h])
    close(M.imag, 0)
    close(M.conj().T @ M, np.eye(2))
    close(H @ M, M*[1, 1+delta])
    return delta


def clock(d, delta):
    m = d-1
    indices = np.arange(d)
    # First k slots on B, complementary pattern on A.
    B = (np.arange(m)[:, None] < indices).astype(int)
    A = 1-B
    EA, EB = (m+bits.sum(axis=0)*delta for bits in (A, B))
    close(EA+EB, m*(2+delta))
    dt = 2*pi/(d*delta)
    cov = np.exp(2j*pi*np.outer(indices, indices)/d)/np.sqrt(d)
    close(cov.conj().T @ cov, np.eye(d))
    close(cov[:, (-indices) % d], cov.conj())
    # Physical time evolution of the uniform superposition, global phases kept.
    for E, expected in ((EA, cov), (EB, cov.conj())):
        U = np.exp(-1j*np.outer(E, dt*indices))/np.sqrt(d)
        close(U, expected*np.exp(-1j*E[0]*dt*indices), tol=2e-10)
    if d <= 9:
        basis = np.arange(2**m)
        rawE = m+np.array([int(x).bit_count() for x in basis])*delta
        subset = np.eye(2**m)[:, (2**np.arange(m)) @ B]
        F = subset @ cov.conj()
        R = (np.eye(2**m)-F @ F.conj().T)/d
        close(rawE[:, None]*subset, subset*EB)
        close(np.unique(rawE).size, d)
        close(sum(np.outer(f, f.conj())+R for f in F.T), np.eye(2**m))
        close(R @ F, 0)
        # A fixed detector commuting with H can mix states of equal energy.
        G = np.zeros_like(R)
        for level in np.unique(rawE):
            same = (rawE == level)
            G[np.ix_(same, same)] = 1/same.sum()
        close(rawE[:, None]*G, G*rawE)
        close(np.diag(F.conj().T @ G @ F), np.full(d, (F.conj().T @ G @ F)[0, 0]))
    return EA, EB, cov, dt


def compare(d, delta, rng):
    EA, EB, F, step = clock(d, delta)
    E = EA[:, None]+EB
    psi = np.eye(d)/np.sqrt(d)
    close(E*psi, (d-1)*(2+delta)*psi)
    close(F @ F.conj().T/np.sqrt(d), psi)
    offsets = np.array([np.diag(f) for f in F.T])
    R = offsets.reshape(d, -1)
    close(R.conj() @ R.T, np.eye(d))
    close(R * E.ravel(), (d-1)*(2+delta)*R)
    # Read the offset jointly. Include all unused subspaces with uniform labels.
    extra = (np.eye(d*d) - R.T @ R.conj())/d
    close(extra @ R.T, 0)
    for s, w in enumerate(offsets):
        table = abs(F.conj().T @ w @ F)**2
        close(table, np.roll(np.eye(d), s, axis=0)/d)
        close(table.sum(axis=0), 1/d)
        close(table.sum(axis=1), 1/d)
        M = np.outer(R[s], R[s].conj()) + extra
        close(E.ravel()[:, None]*M, M*E.ravel())
        close(np.diag(R.conj() @ M @ R.T), np.eye(d)[s])
    # Static mixture of matching phase states. Its conditioned density agrees.
    copies = np.array([np.outer(f, f.conj()) for f in F.T])/np.sqrt(d)
    for f in F.T:
        u = psi.T @ f.conj()
        rho = np.outer(u, u.conj())
        rows = copies.transpose(0, 2, 1) @ f.conj()
        close(rows.T @ rows.conj(), rho)
        close(d*rho, np.outer(f.conj(), f))
    energy_error = np.linalg.norm((E-(d-1)*(2+delta))*copies)
    close(energy_error, delta*np.sqrt((d*d-1)/6))
    overlap = copies.reshape(d, -1) @ psi.ravel().conj()
    close(np.linalg.norm(overlap)**2, 1/d)
    # Copying the energy index leaves sharp total energy and erases timing.
    recorded = np.eye(d)[:, :, None]*psi
    close(E*recorded, (d-1)*(2+delta)*recorded)
    for b in (0, .2, .75, 1):
        source = np.concatenate([np.sqrt(b)*psi[None], np.sqrt(1-b)*recorded])
        table = np.sum(abs(F.conj().T @ source @ F)**2, axis=0)
        close(table, b*np.eye(d)/d + (1-b)/d**2)
        yes = np.linalg.norm(source.reshape(-1, d*d) @ psi.ravel().conj())**2
        close(yes, np.trace(table))
        close(yes, b+(1-b)/d)
    for _ in range(10):
        x, y = rng.normal(size=(2, d)) + 1j*rng.normal(size=(2, d))
        w = np.outer(x, y)
        assert abs(np.vdot(psi, w))**2 <= np.linalg.norm(w)**2/d+1e-12
    print(f"d={d:2d} slots per bank={d-1:2d} step={step:9.5f} "
          f"labels=1 copy test={1/d:.7f} copied time RMS={energy_error:.7f}")


def resolution(d, rng):
    # Uniform prior, arbitrary sampling times and a joint decoder on the bank.
    for m in range(1, min(6, d)):
        spectrum = np.array([i.bit_count() for i in range(2**m)])
        x = rng.normal(size=(2, 2**m))
        u = x[0]+1j*x[1]
        u /= np.linalg.norm(u)
        for _ in range(3):
            times = rng.uniform(-pi, pi, d)
            waves = u*np.exp(-1j*np.outer(times, spectrum))
            x = rng.normal(size=(2, d*2**m, 2**m))
            read = np.linalg.qr(x[0]+1j*x[1])[0].reshape(d, 2**m, 2**m)
            score = np.linalg.norm(np.einsum("ijk,ik->ij", read, waves))**2/d
            assert score <= (m+1)/d+1e-12
        # A flat state over one representative of each energy from 0 to m
        # and a Fourier frame give equality even with more labels than energies.
        F = np.exp(2j*pi*np.outer(np.arange(d), np.arange(m+1))/d)/np.sqrt(d)
        close(F.conj().T @ F, np.eye(m+1))
        close(np.mean(abs(np.diag(F @ F.conj().T)*np.sqrt(d/(m+1)))**2), (m+1)/d)


def main():
    rng = np.random.default_rng(1508)
    for n, q in ((3, 2), (4, 3), (5, 2), (6, 4)):
        delta = find_levels(n, q)
        print(f"Standing waves n={n} q={q} spacing={delta:.10g}")
    for d in range(2, 13):
        compare(d, delta, rng)
        resolution(d, rng)
    print("PASS: stationary registers, both time laws, offsets, two copies and resolution")


if __name__ == "__main__":
    main()
