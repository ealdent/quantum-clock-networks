"""Two stationary wall rings, both orientations, and three readouts.

Build full one-ring product matrices for n=3,4,5. At n=6 generate the
384 legal basis words and their couplings by the microscopic rules.
Apply the two-ring operator without storing a square matrix of order dim².
Independent checks of eigenvectors, currents, static copies and the
reduced density matrices use physical coordinates throughout.
"""
from math import pi, sin, sqrt

import numpy as np
from scipy.sparse import diags, eye

from check_clock_graph import OFF, code, ring, upward, words
from check_clock_memory import close, network
from check_clock_token import arcs, folded, laplacian, pairs, tag
from check_clock_wall import broken


def profile(n):
    h = folded(n, 1).toarray()
    values, vectors = np.linalg.eigh(h)
    v = abs(vectors[:, 0])
    assert np.all(v > 0)
    # The first row gives a stable value even when the spacing is tiny.
    delta = 4*sin(pi/n)**2*v[0]/v.sum()
    close(delta, values[0])
    close(h @ v, delta*v)
    V = v.sum()/sqrt(v.size)
    assert 0 < V < 1
    assert v[0] <= min(v)+1e-12
    assert max(v) <= (1+n*4*sin(pi/n)**2)*v[0]+1e-12
    return v, delta, V


def physical(n, q):
    graph = ring(n)
    basis = {code(x): x for x in words(graph, (0,))}
    assert len(basis) == 5**n
    index, dock, locations, packed = {}, {}, [], []
    for t, a, b in arcs(n):
        row = tag(n, t, a, b)
        for c in range(q):
            color = tuple((c - (t-j) % n) % q for j in range(n))
            assert broken(color, q) == (t,)
            if a < 0:
                dock[t, c] = len(index)
            index[row, color] = len(index)
            locations.append(t)
            packed.append(np.ravel_multi_index(
                tuple(q*int(j)+s for j, s in zip(row, color)), (5*q,)*n))
    links, slides = [], []
    for (row, color), i in index.items():
        t, = broken(color, q)
        for k, y in upward(graph, basis[row], (0,)*n):
            if sum(b is not OFF for b in y[k][0]) == (k != t):
                links.append((i, index[code(y), color]))
        j = (t+1) % n
        if row[t] == row[j] == "0":
            other = list(color)
            other[j] = (color[t]+1) % q
            link = i, index[row, tuple(other)]
            assert link == (dock[t, color[t]], dock[j, other[j]])
            slides.append(link)
    h = laplacian(len(index), links+slides, np.ones(len(index)))
    assert len(slides) == n*q
    raw = (5*q)**n
    if n < 6:
        full = network(n, q)
        # All columns, including all couplings out of the legal sector.
        subset = full[packed, :]
        assert subset.nnz == h.nnz
        close((subset[:, packed] - h).nnz, 0)
        all_colors = np.array(np.unravel_index(np.arange(raw), (q*5,)*n)) % q
        detector = (all_colors[1] != (all_colors[0]+1) % q).astype(float)
        comm = (diags(detector) @ full - full @ diags(detector)).tocsr()
        assert np.diff(comm.indptr).max() == 2
        close((comm + comm.T).nnz, 0)
        # Each off-diagonal entry uses only rows -1,0,1 and colors -1,0,1,2.
        x, y = comm.nonzero()
        left, right = (np.array(np.unravel_index(k, (q*5,)*n)) for k in (x, y))
        assert np.all(left//q == right//q)
        assert np.all(left[2:] == right[2:])
        local = np.vstack((left[[-1, 0, 1]], left[2] % q, right[:2] % q,
                           comm.data)).T
        _, counts = np.unique(local, axis=0, return_counts=True)
        if n >= 4:
            assert np.all(counts == 5*(5*q)**(n-4))
        print(f"Full H n={n} q={q} dim={raw} local commutator entries={len(x)}")
    return h, np.array(locations), np.array(slides)


def eigenstates(n, q, h, loc):
    v, d, V = profile(n)
    phase = np.exp(2j*pi*np.arange(n)/n)
    g = np.full(len(loc), 1/sqrt(len(loc)))
    r = np.tile(np.repeat(v, q), n)*phase[loc]/sqrt(n*q)
    # Columns: rest, forward, reverse. Do not insert shape functions
    # into h during this test.
    modes = np.column_stack([g, r, r.conj()])
    close(modes.conj().T @ modes, np.eye(3))
    close(h @ modes, modes*[1, 1+d, 1+d])
    psi = (np.outer(g, r) + np.outer(r, g))/sqrt(2)
    close((h @ psi) + (h @ psi.T).T, (2+d)*psi)
    close(np.linalg.norm(psi), 1)
    return modes, psi, phase, d, V


def source_checks(n, h, loc, slides, modes, psi, phase, d, V):
    g, r = modes.T[:2]
    x, y = slides.T
    J = np.sum(2*(psi[x].conj()*psi[y]).imag)
    v = profile(n)[0]
    close(J, v[0]**2*sin(2*pi/n))
    pi_step = 2*pi/(n*d)
    assert 0 < J*pi_step < 1
    x, y = h.nonzero()
    # Check zero divergence at every vertex of the first ring.
    terms = np.einsum("ij,ij->i", psi[x].conj(), psi[y])
    close(np.bincount(x, weights=terms.imag, minlength=len(g)), 0)
    # Row copying is separable and exactly reproduces conditional densities.
    # Its squared energy width is a sum over the copied basis labels.
    a, b = psi @ g.conj(), psi @ r.conj()
    plus = abs(a + phase[loc]*b)**2/2
    minus = abs(a - phase[loc]*b)**2/2
    close((plus-minus).sum(), V)
    close(plus+minus, (abs(psi)**2).sum(axis=1))
    off = h - diags(h.diagonal())
    residual = (h @ psi.T).T + (h.diagonal()-2-d)[:, None]*psi
    second_moment = (np.linalg.norm(residual)**2 +
                     (abs(psi)**2).sum(axis=1) @ np.asarray(off.power(2).sum(axis=0)).ravel())
    assert second_moment >= (d*V/2)**2
    for t in range(n):
        rows = psi[loc == t]
        rho = n*rows.T @ rows.conj()
        copy = sum(n*np.outer(row, row.conj()) for row in rows)
        close(copy, rho)
    print(f"n={n} spacing={d:.10g} step={pi_step:.8g} V²={V*V:.9f} "
          f"J={J:.9g} J*step={J*pi_step:.9f}")
    print(f"  W={V:.9f} separable RMS >= {d*V/2:.9g} copied RMS={sqrt(second_moment):.8g}")

def meter_response(n, h, loc, modes, psi, phase, d, V):
    g, a, b = modes.T
    bright = (a+b)/sqrt(2)
    link = np.outer(g, bright.conj())
    identity = eye(len(g), format="csr")
    flag = diags((loc == 0).astype(float))
    flow = 1j*(flag @ h - h @ flag)
    centered = d*(flag - identity/n)
    nearby = d*V/(n*(d+2))
    for name, gain in (("wall", V), ("balanced", 1/sqrt(2)), ("local", nearby)):
        effects = []
        for t, z in enumerate(phase):
            if name == "wall":
                op = diags((loc == t).astype(float))
            elif name == "balanced":
                op = (np.eye(len(g)) + z*link + z.conjugate()*link.conj().T)/n
            else:
                op = (identity + (z.real*centered+z.imag*flow)/(d+2))/n
            # Compress only after applying the physical operators.
            effects.append(modes.conj().T @ (op @ modes))
            if n <= 4:
                dense = op if name == "balanced" else op.toarray()
                assert np.linalg.eigvalsh(dense).min() > -2e-12
            if t == 1:
                # Trace A before projecting the resulting matrix on B.
                direct = n*psi.T @ (op.T @ psi.conj())
        E = np.array(effects)
        close(E.sum(axis=0), np.eye(3))
        close(E.conj().transpose(0, 2, 1), E)
        close(n*np.diagonal(E, axis1=1, axis2=2), 1)
        assert np.linalg.eigvalsh(E).min() > -2e-12
        close(E[:, 0, 1]*n, phase*gain)
        close(E[:, 0, 2]*n, (phase.conj() if name == "wall" else phase)*gain)
        coeff = phase.conj() @ E[:, 0, 1:]
        assert np.linalg.norm(coeff) < 1+5e-12
        if name == "balanced":
            close(np.linalg.norm(coeff), 1)
        rho = []
        for wave in (psi, psi.conj()):
            w = modes.conj().T @ wave @ modes.conj()
            rho.append(n * (w.T @ E.transpose(0, 2, 1) @ w.conj()))
        close(direct, modes @ rho[0][1] @ modes.conj().T)
        for p in (0, .27, .5, 1):
            state = p*rho[0] + (1-p)*rho[1]
            close(np.trace(state, axis1=1, axis2=2), 1)
            joint = np.einsum("tij,rji->tr", state, E)/n
            close(joint.sum(axis=0), 1/n)
            close(joint, (1+gain**2*(np.outer(phase, phase.conj())).real)/n**2)
            # The gap fixes the common phase on BOTH transitions.
            transitions = state[:, 0, 1:]
            if name == "wall" and 0 < p < 1:
                obstruction = transitions @ [1-p, -p]
                close(obstruction, 1j*p*(1-p)*V*phase.imag)
                assert abs(obstruction[1]) > 1e-7
            else:
                sign = -1 if name == "wall" and p == 0 else 1
                for t in range(n):
                    time = sign*t*2*pi/(n*d)
                    # Include the common energy offset.
                    unitary = np.exp(-1j*np.array([1, 1+d, 1+d])*time)
                    close(state[t], np.outer(unitary, unitary.conj())*state[0])
        if name == "local":
            assert gain**2 > 0
            close((joint[0, 0]*n**2-1).real, gain**2)
    print(f"  Equal mixture, contrast: wall={V**2:.9f} (orbit fails), "
          f"balanced=0.5, local={nearby**2:.9g}")


def scale():
    print("Asymptotic ratios. Each column tends to one.")
    print(" n     spacing    step       current    contrast   two-local")
    for n in (6, 12, 24, 36, 48):
        v, d, V = profile(n)
        step = 2*pi/(n*d)
        J = v[0]**2*sin(2*pi/n)
        beta = d*V/(n*(d+2))
        stats = (d*n**4/(8*pi**2), step*4*pi/n**3, J*n**3/(4*pi), V*V,
                 n**10*beta**2/(16*pi**4))
        assert 0 < step*J < 1 and np.all(np.array(stats) > 0)
        print(f"{n:2d}  " + " ".join(f"{a:10.6f}" for a in stats))


def main():
    for n, q in ((3, 2), (4, 3), (5, 2), (6, 4)):
        h, loc, slides = physical(n, q)
        data = eigenstates(n, q, h, loc)
        source_checks(n, h, loc, slides, *data)
        meter_response(n, h, loc, *data)
    scale()
    print("PASS: eigenvectors, stationary pair, flux, copying, density matrices, three meters")


if __name__ == "__main__":
    main()
