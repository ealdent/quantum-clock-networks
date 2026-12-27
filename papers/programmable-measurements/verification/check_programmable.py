# SPDX-License-Identifier: Apache-2.0
"""Independent numerical checks accompanying Paper IV (programmable quantum measurements)."""
from __future__ import annotations

from itertools import product
import math

import numpy as np


def random_unitary(d: int, rng: np.random.Generator) -> np.ndarray:
    z = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    q, r = np.linalg.qr(z)
    ph = np.diag(r) / np.abs(np.diag(r))
    return q * ph[np.newaxis, :]


def op_norm(A: np.ndarray) -> float:
    return float(np.linalg.norm(A, ord=2))


def mat_sqrt_psd(H: np.ndarray) -> np.ndarray:
    vals, vecs = np.linalg.eigh((H + H.conj().T) / 2.0)
    vals = np.clip(vals, 0.0, None)
    return (vecs * np.sqrt(vals)[np.newaxis, :]) @ vecs.conj().T


def chart_u(X: np.ndarray) -> np.ndarray:
    """Explicit zero-series unitary chart U(X) = sqrt(I + X^2) + X for skew-Hermitian X."""
    d = X.shape[0]
    S = mat_sqrt_psd(np.eye(d, dtype=complex) + X @ X)
    return S + X


def off_block_coords(ranks: tuple[int, ...]) -> list[tuple[int, int, int]]:
    """Basis indices (a, b, part) with block(a) < block(b), part in {0=real, 1=imag}."""
    block_of = []
    for j, rj in enumerate(ranks):
        block_of.extend([j] * rj)
    d = len(block_of)
    coords = []
    for a in range(d):
        for b in range(a + 1, d):
            if block_of[a] != block_of[b]:
                coords.append((a, b, 0))
                coords.append((a, b, 1))
    return coords


def skew_from_coords(d: int, coords: list[tuple[int, int, int]], x: np.ndarray) -> np.ndarray:
    X = np.zeros((d, d), dtype=complex)
    for val, (a, b, part) in zip(x, coords):
        if part == 0:
            X[a, b] += val
            X[b, a] -= val
        else:
            X[a, b] += 1j * val
            X[b, a] += 1j * val
    return X


def canon_projs(ranks: tuple[int, ...]) -> list[np.ndarray]:
    d = sum(ranks)
    projs = []
    offset = 0
    for rj in ranks:
        P = np.zeros((d, d), dtype=complex)
        for i in range(offset, offset + rj):
            P[i, i] = 1.0
        projs.append(P)
        offset += rj
    return projs


def check_exponents():
    print("1. Exact scaling exponents D_*(delta) = Theta(delta^{-alpha})")
    print("   d | binary rank-k max = floor(d^2/4) | rank-1 basis d(d-1)/2 | Perez-Garcia [(d-1)/2, d(d-1)] | SU(d) (d^2-1)/2")
    for d in range(2, 9):
        bin_vals = [k * (d - k) for k in range(d + 1)]
        bin_max = max(bin_vals)
        assert bin_max == (d * d) // 4
        rank1 = (d * (d - 1)) // 2
        pg_lo = (d - 1) / 2.0
        pg_hi = d * (d - 1)
        su = (d * d - 1) / 2.0
        assert pg_lo <= rank1 <= pg_hi
        print(f"   {d} | {bin_max:32d} | {rank1:21d} | [{pg_lo:4.1f}, {pg_hi:4d}]                   | {su:5.1f}")
    print("   PASS\n")


def check_naimark_dilation_and_reuse():
    print("2. Naimark phase-kickback unitary dilation and coherent query error")
    rng = np.random.default_rng(20261226)
    for d, ranks in [(2, (1, 1)), (3, (1, 2)), (3, (1, 1, 1))]:
        m = len(ranks)
        U = random_unitary(d, rng)
        P0 = canon_projs(ranks)
        P = [U @ Pj @ U.conj().T for Pj in P0]
        z = np.exp(2j * np.pi * np.arange(m) / m)
        U_P = sum(zj * Pj for zj, Pj in zip(z, P))
        assert op_norm(U_P.conj().T @ U_P - np.eye(d)) < 1e-13

        for delta in [1e-1, 1e-2, 1e-4]:
            # Depolarize the projectors by mixing with the uniform POVM.
            # Worst-case TV error on pure states is at most delta.
            eps = min(0.9, delta)
            E = [(1.0 - eps) * Pj + (eps / m) * np.eye(d, dtype=complex) for Pj in P]
            # Verify TV error <= delta on 200 random pure states
            max_tv = 0.0
            for _ in range(200):
                v = rng.normal(size=d) + 1j * rng.normal(size=d)
                v /= np.linalg.norm(v)
                tv = 0.5 * sum(abs(np.real(v.conj() @ ((Ej - Pj) @ v))) for Ej, Pj in zip(E, P))
                max_tv = max(max_tv, tv)
            assert max_tv <= delta + 1e-12

            # Explicit Naimark isometry V: C^d -> C^d x C^m, v |-> sum_j (sqrt(E_j) v) x |j>
            V = np.zeros((d * m, d), dtype=complex)
            for j, Ej in enumerate(E):
                V[j * d : (j + 1) * d, :] = mat_sqrt_psd(Ej)
            assert op_norm(V.conj().T @ V - np.eye(d)) < 1e-12

            # Extend V to unitary U_dil on C^(d*m) via QR on orthogonal complement
            q_full, _ = np.linalg.qr(np.hstack([V, rng.normal(size=(d * m, d * m - d))]))
            # Preserve exact first d columns as V
            Q_orth = q_full[:, d:]
            U_dil = np.hstack([V, Q_orth])
            assert op_norm(U_dil.conj().T @ U_dil - np.eye(d * m)) < 1e-11

            # Phase-kickback unitary W = U_dil^dagger (I_d x diag(z)) U_dil
            Z_diag = np.kron(np.diag(z), np.eye(d, dtype=complex))
            W = U_dil.conj().T @ Z_diag @ U_dil
            assert op_norm(W.conj().T @ W - np.eye(d * m)) < 1e-11

            # Ancilla embedding J: C^d -> C^(d*m) onto ancilla 0 (first d rows)
            J = np.zeros((d * m, d), dtype=complex)
            J[:d, :] = np.eye(d, dtype=complex)
            # Check compression J^dagger W J = sum_j z_j E_j
            comp = J.conj().T @ W @ J
            expected_comp = sum(zj * Ej for zj, Ej in zip(z, E))
            assert op_norm(comp - expected_comp) < 1e-11

            # Check coherent query error ||W J - J U_P||_op <= sqrt(2 m delta)
            query_err = op_norm(W @ J - J @ U_P)
            bound = math.sqrt(2.0 * m * delta)
            assert query_err <= bound + 1e-12

            print(
                f"   d={d}, ranks={ranks}, delta={delta:.0e}: "
                f"max_tv={max_tv:.2e}, ||WJ-JU_P||={query_err:.4e} <= sqrt(2m delta)={bound:.4e}"
            )
    print("   PASS\n")


def check_program_reuse_across_queries():
    """Five queries that reuse one mixed program register, with a random system unitary between calls.

    The detector is T_j = sum_p P^(p)_j (x) |p><p| on C^d (x) C^D with a classical program
    sigma = diag(w).  Its induced effects E_j = sum_p w_p P^(p)_j approximate a target P, and
    delta = (1/2) sum_j ||E_j - P_j||_op bounds the worst-case total variation error from above.
    The check follows Lemma 8 and Proposition 9(a): the purified program is prepared once and the
    same dilated unitary acts on the same program, ancilla and purifying registers at every query.
    """
    print("3. Reuse of one program register across five interleaved coherent queries")
    rng = np.random.default_rng(20261227)
    D, s = 3, 5
    for d, ranks in [(2, (1, 1)), (3, (1, 2)), (3, (1, 1, 1))]:
        m = len(ranks)
        n = d * D
        coords = off_block_coords(ranks)
        P0 = canon_projs(ranks)
        z = np.exp(2j * np.pi * np.arange(m) / m)
        frame = random_unitary(d, rng)
        P = [frame @ Pj @ frame.conj().T for Pj in P0]
        U_P = sum(zj * Pj for zj, Pj in zip(z, P))
        for eta in [3e-1, 1e-1, 1e-2]:
            # D nearby projective measurements and a classical program over their labels
            w = rng.dirichlet(np.ones(D))
            grid = []
            for _ in range(D):
                X = skew_from_coords(d, coords, eta * rng.uniform(-0.5, 0.5, size=len(coords)))
                Vp = frame @ chart_u(X)
                grid.append([Vp @ Pj @ Vp.conj().T for Pj in P0])
            E = [sum(w[p] * grid[p][j] for p in range(D)) for j in range(m)]
            delta = 0.5 * sum(op_norm(Ej - Pj) for Ej, Pj in zip(E, P))
            bound = math.sqrt(2.0 * m * delta)

            # Joint POVM on C^d (x) C^D (index a*D + p); each T_j is a projector, so sqrt(T_j) = T_j
            T = []
            for j in range(m):
                Tj = np.zeros((n, n), dtype=complex)
                for p in range(D):
                    label = np.zeros((D, D), dtype=complex)
                    label[p, p] = 1.0
                    Tj += np.kron(grid[p][j], label)
                T.append(Tj)
            assert op_norm(sum(T) - np.eye(n)) < 1e-12
            V = np.vstack(T)
            assert op_norm(V.conj().T @ V - np.eye(n)) < 1e-11
            q_full, _ = np.linalg.qr(np.hstack([V, rng.normal(size=(m * n, m * n - n))]))
            U_dil = np.hstack([V, q_full[:, n:]])
            assert op_norm(U_dil.conj().T @ U_dil - np.eye(m * n)) < 1e-10
            W = U_dil.conj().T @ np.kron(np.diag(z), np.eye(n, dtype=complex)) @ U_dil
            W_act = np.kron(W, np.eye(D, dtype=complex))  # trivial on the purifying register K

            # J_sigma v = |0>_A (x) v (x) psi_sigma with psi_sigma = sum_p sqrt(w_p) |p>_P |p>_K
            J = np.zeros((m * n * D, d), dtype=complex)
            for a in range(d):
                for p in range(D):
                    J[(a * D + p) * D + p, a] = math.sqrt(w[p])
            assert op_norm(J.conj().T @ J - np.eye(d)) < 1e-12
            comp = J.conj().T @ W_act @ J
            assert op_norm(comp - sum(zj * Ej for zj, Ej in zip(z, E))) < 1e-10

            single = op_norm(W_act @ J - J @ U_P)
            assert single <= bound + 1e-10

            v = rng.normal(size=d) + 1j * rng.normal(size=d)
            v /= np.linalg.norm(v)
            real_vec = J @ v
            ideal_vec = v.copy()
            for t in range(1, s + 1):
                K_t = random_unitary(d, rng)
                K_full = np.kron(np.kron(np.eye(m), np.kron(K_t, np.eye(D))), np.eye(D))
                real_vec = K_full @ (W_act @ real_vec)
                ideal_vec = K_t @ (U_P @ ideal_vec)
                drift = float(np.linalg.norm(real_vec - J @ ideal_vec))
                assert drift <= t * bound + 1e-10
            print(
                f"   d={d}, ranks={ranks}, D={D}, eta={eta:.0e}: delta={delta:.3e}, "
                f"single query={single:.4e} <= {bound:.4e}, "
                f"{s}-query drift={drift:.4e} <= {s * bound:.4e}"
            )
    print("   PASS\n")


def check_randomized_rounding():
    print("4. Randomized rounding on U(X)=sqrt(I+X^2)+X within the chart and mesh bounds")
    rng = np.random.default_rng(20261227)
    for d, ranks in [(2, (1, 1)), (3, (1, 2)), (3, (1, 1, 1))]:
        coords = off_block_coords(ranks)
        q = len(coords)
        assert q == d * d - sum(r * r for r in ranks)
        P0 = canon_projs(ranks)
        # Keep one interior point fixed as h varies. Scale the whole vector so
        # the Frobenius radius, rather than each coordinate, controls the chart.
        x = rng.uniform(-0.06, 0.06, size=q)
        x /= max(1.0, 9.0 * np.linalg.norm(skew_from_coords(d, coords, x), "fro"))
        X = skew_from_coords(d, coords, x)
        assert np.linalg.norm(X, "fro") <= 1 / 8
        Ux = chart_u(X)
        assert op_norm(Ux.conj().T @ Ux - np.eye(d)) < 1e-13
        target = [Ux @ Pj @ Ux.conj().T for Pj in P0]

        def check_cell(h, theta):
            # ProgMeas.chart_rounding_frob_bound, including its hypotheses.
            assert h > 0 and math.sqrt(2 * q) * h <= 1 / 4
            assert np.all((0 <= theta) & (theta <= 1))
            avg = [np.zeros_like(Pj) for Pj in P0]
            for corner in product((0, 1), repeat=q):
                w = np.prod(np.where(corner, theta, 1 - theta))
                point = x + h * (np.asarray(corner) - theta)
                U = chart_u(skew_from_coords(d, coords, point))
                for j, Pj in enumerate(P0):
                    avg[j] += w * (U @ Pj @ U.conj().T)
            errors = [E - Pj for E, Pj in zip(avg, target)]
            worst = max(np.linalg.norm(err, "fro") for err in errors)
            assert worst <= 42 * q * h**2 + 1e-12
            tv_bound = 0.5 * sum(op_norm(err) for err in errors)
            assert tv_bound <= 21 * len(P0) * q * h**2 + 1e-12
            return tv_bound, worst

        # Midpoints maximize coordinate variance. Measure the average and
        # a deterministic nearest corner at the same point on each mesh.
        hs = [2.0 ** (-k) for k in range(4, 9)]
        rand_errs, det_errs, frob_ratios = [], [], []
        for h in hs:
            err, worst = check_cell(h, np.full(q, 0.5))
            rand_errs.append(err)
            frob_ratios.append(worst / (42 * q * h**2))
            U = chart_u(skew_from_coords(d, coords, x + 0.5 * h))
            det_errs.append(0.5 * sum(op_norm(U @ Pj @ U.conj().T - P)
                                      for Pj, P in zip(P0, target)))

        h = 2.0 ** (-5)
        for _ in range(10):
            _, worst = check_cell(h, rng.random(q))
            frob_ratios.append(worst / (42 * q * h**2))

        # Secant slopes over the two finest refinements.
        slope_r = math.log(rand_errs[-3] / rand_errs[-1]) / math.log(hs[-3] / hs[-1])
        slope_d = math.log(det_errs[-3] / det_errs[-1]) / math.log(hs[-3] / hs[-1])
        assert 1.98 <= slope_r <= 2.02, f"Unexpected randomized slope {slope_r}"
        assert 0.98 <= slope_d <= 1.02, f"Unexpected deterministic slope {slope_d}"
        print(
            f"   d={d}, ranks={ranks}, q={q}: ||X||_F={np.linalg.norm(X, 'fro'):.5f}, "
            f"{len(frob_ratios)} cells, max effect Frobenius error / (42 q h^2)={max(frob_ratios):.4f}"
        )
        print(
            f"     h=2^-8: randomized TV bound={rand_errs[-1]:.3e} (slope {slope_r:.3f}), "
            f"deterministic TV bound={det_errs[-1]:.3e} (slope {slope_d:.3f})"
        )
    print("   PASS\n")


def check_binary_povm_convex_decomposition():
    print("5. Spectral threshold convex decomposition of arbitrary binary POVMs")
    rng = np.random.default_rng(20261228)
    for d in [2, 3, 4, 6]:
        max_recon = 0.0
        for _ in range(50):
            U = random_unitary(d, rng)
            eigs = rng.uniform(0.0, 1.0, size=d)
            E0 = (U * eigs[np.newaxis, :]) @ U.conj().T
            E1 = np.eye(d, dtype=complex) - E0

            # Sort eigenvalues descending: 1 >= lam_1 >= ... >= lam_d >= 0
            vals, vecs = np.linalg.eigh(E0)
            order = np.argsort(vals)[::-1]
            vals = vals[order]
            vecs = vecs[:, order]
            t = np.concatenate(([1.0], vals, [0.0]))
            w = t[:-1] - t[1:]
            assert np.all(w >= -1e-15) and abs(np.sum(w) - 1.0) < 1e-14

            recon0 = np.zeros((d, d), dtype=complex)
            recon1 = np.zeros((d, d), dtype=complex)
            for k in range(d + 1):
                Vk = vecs[:, :k]
                Pk0 = Vk @ Vk.conj().T if k > 0 else np.zeros((d, d), dtype=complex)
                Pk1 = np.eye(d, dtype=complex) - Pk0
                assert abs(np.trace(Pk0) - k) < 1e-12
                assert op_norm(Pk0 @ Pk0 - Pk0) < 1e-12
                recon0 += w[k] * Pk0
                recon1 += w[k] * Pk1
            err = max(op_norm(recon0 - E0), op_norm(recon1 - E1))
            max_recon = max(max_recon, err)
            assert err < 1e-13
        print(f"   d={d}: 50 random binary POVMs decomposed into <= {d + 1} projectors, max error={max_recon:.2e}")
    print("   PASS\n")


def main():
    check_exponents()
    check_naimark_dilation_and_reuse()
    check_program_reuse_across_queries()
    check_randomized_rounding()
    check_binary_povm_convex_decomposition()
    print("PASS: all independent numerical checks succeeded.")


if __name__ == "__main__":
    main()
