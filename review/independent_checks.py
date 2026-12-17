#!/usr/bin/env python3
"""Independent numerical checks for the review. Not part of the original repository.

None of this reuses the path argument of Sections 9-10 or the code in
verification/. It tests the claims from the other side:

A. Protocols, simulated directly from their Kraus operators.
   - Section 5 relay on the balanced triangle: 0.5580127 with jointly
     consistent corrections and sqrt(5)/4 with one calibration per pair.
   - Theorem 3 on the triangle: one chosen pair reaches (1+sqrt 2)/4.

B. Theorem 5 and Section 11 as optimisation problems.
   Section 9 reduces the two-pair problem to one real symmetric matrix H with
       H >= 0,   H^{T_A} >= 0 for every set of stations A,
       Pi_x H Pi_x = Pi_x for every sector of local totals x,
       S_f = sum_x <Pi_x psi| H |Pi_{x+f} psi>     for f = g, h.
   Every such H is in turn realised by the covariant measurement with seed H,
   so max (S_g + S_h) over this set is exactly the best two-pair score for
   measurements positive under every partial transpose. That maximum is a
   semidefinite program. We solve it and compare with the paper's bound
       (M_g - S_g) + (M_h - S_h) >= p / (64 D^2).

   H is taken real and invariant under the local rotations that fix both
   contrasts. Both reductions preserve feasibility and the objective. The
   invariance makes H and each partial transpose block diagonal. One run
   repeats the triangle without that reduction as a check on it.

   Every reported upper bound is certified after the fact from the dual
   matrices, not taken from the solver's status. For Y_k >= 0 and any feasible
   point v, with blocks B_k v + C_k >= 0 and every |v_i| <= 1,
       c.v <= sum_k <Y_k, C_k> + || c + sum_k B_k^T Y_k ||_1 .

Run:  python review/independent_checks.py [--d2]
Needs numpy, scipy and cvxpy (see review/requirements.txt).
"""
from __future__ import annotations

import itertools
import math
import sys

import cvxpy as cp
import numpy as np
import scipy.sparse as sp

TOL = 1e-6          # slack allowed when comparing a certified number with a bound
FAILURES: list[str] = []


def expect(cond: bool, msg: str) -> None:
    if not cond:
        FAILURES.append(msg)
        print("   !! FAILED:", msg)


# --------------------------------------------------------------------------
# The ring model
# --------------------------------------------------------------------------
class Ring:
    """n stations on a cycle. Edge i joins station i (holds n_i) and i+1 (holds D-n_i).

    Station i owns two registers: the tail of edge i and the head of edge i-1.
    Its local basis is (tail, head) and its local total is tail + head.
    The full space keeps every product basis state, including those whose two
    link ends do not add up to D.
    """

    def __init__(self, n: int, D: int, amps=None):
        self.n, self.D = n, D
        if amps is None:
            amps = [np.full(D + 1, 1 / math.sqrt(D + 1))] * n
        self.amps = [np.asarray(a, float) for a in amps]
        for a in self.amps:
            assert len(a) == D + 1 and np.all(a > 0) and abs(a @ a - 1) < 1e-12
        self.loc = list(itertools.product(range(D + 1), repeat=2))
        self.dl = len(self.loc)
        self.states = np.array(list(itertools.product(range(self.dl), repeat=n)))
        self.N = len(self.states)
        self.radix = self.dl ** np.arange(n - 1, -1, -1)
        assert np.array_equal(self.states @ self.radix, np.arange(self.N))
        locnum = np.array([t + h for t, h in self.loc])
        self.x = locnum[self.states]                       # (N, n) local totals
        self.psi = np.zeros(self.N)
        self.config_index = {}
        for occ in itertools.product(range(D + 1), repeat=n):
            st = [self.loc.index((occ[i], D - occ[i - 1])) for i in range(n)]
            idx = int(np.dot(st, self.radix))
            self.config_index[occ] = idx
            self.psi[idx] = math.prod(self.amps[i][occ[i]] for i in range(n))
        assert abs(self.psi @ self.psi - 1) < 1e-12
        self.sector: dict[tuple, list[int]] = {}
        for i, xv in enumerate(map(tuple, self.x)):
            self.sector.setdefault(xv, []).append(i)
        self.P = {xv: float(self.psi[ix] @ self.psi[ix]) for xv, ix in self.sector.items()}
        self.p_min = min(v for v in self.P.values() if v > 1e-15)

    def contrast(self, pair) -> tuple:
        f = [0] * self.n
        f[pair[0]] += 1
        f[pair[1]] -= 1
        return tuple(f)

    def steps(self, f):
        """Sectors x with x and x+f both occupied."""
        out = []
        for xv, p in self.P.items():
            yv = tuple(a + b for a, b in zip(xv, f))
            if p > 1e-15 and self.P.get(yv, 0) > 1e-15:
                out.append((xv, yv))
        return out

    def ceiling(self, f) -> float:
        """M_f = sum_x sqrt(P_x P_{x+f})."""
        return sum(math.sqrt(self.P[x] * self.P[y]) for x, y in self.steps(f))

    def sector_entry(self, x, y):
        """(a, b, coef) with sum coef*H[a,b] = <psi_x| H |psi_y> on normalised sectors."""
        ia, ib = np.array(self.sector[x]), np.array(self.sector[y])
        a, b = np.meshgrid(ia, ib, indexing="ij")
        coef = np.outer(self.psi[ia], self.psi[ib]) / math.sqrt(self.P[x] * self.P[y])
        keep = coef != 0
        return a[keep], b[keep], coef[keep]


def station_subsets(n: int):
    """One representative of each bipartition (A and its complement are transposes)."""
    reps = []
    for r in range(n // 2 + 1):
        for A in itertools.combinations(range(n), r):
            comp = tuple(i for i in range(n) if i not in A)
            if len(A) == len(comp) and A > comp:
                continue
            reps.append(A)
    return reps


def components(n: int, pairs):
    parent = list(range(n))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for a, b in pairs:
        parent[find(a)] = find(b)
    groups: dict[int, list[int]] = {}
    for i in range(n):
        groups.setdefault(find(i), []).append(i)
    return [np.array(g) for g in groups.values()]


# --------------------------------------------------------------------------
# Index bookkeeping for H and its partial transposes
# --------------------------------------------------------------------------
class Structure:
    """Free entries of one real symmetric H and the blocks of each partial transpose.

    With reduce=True an entry H[a,b] may be nonzero only if x(a)-x(b) lies in
    the lattice spanned by the contrasts in `pairs`. For contrasts of the form
    e_a - e_b that lattice is 'the sum of x over each connected component of
    the pair graph agrees'. For the transpose on A the same statement holds
    with the sign of x flipped on A, which gives the block labels directly.
    """

    def __init__(self, ring: Ring, pairs, reduce: bool = True):
        self.ring = ring
        n, N = ring.n, ring.N
        S = ring.states
        comps = components(n, pairs)
        self.subsets = station_subsets(n)
        raw = []
        for A in self.subsets:
            mask = np.zeros(n, bool)
            mask[list(A)] = True
            sign = np.where(mask, -1, 1)
            if reduce:
                key = np.stack([(ring.x[:, K] * sign[K]).sum(axis=1) for K in comps], axis=1)
            else:
                key = np.zeros((N, 1), int)
            groups: dict[tuple, list[int]] = {}
            for i, k in enumerate(map(tuple, key)):
                groups.setdefault(k, []).append(i)
            for I in groups.values():
                I = np.array(I)
                SA = S[I]
                # entry (p, q) of the transposed matrix is H[u, v] with the A digits swapped
                U = np.where(mask, SA[None, :, :], SA[:, None, :])
                V = np.where(mask, SA[:, None, :], SA[None, :, :])
                iu, iv = U @ ring.radix, V @ ring.radix
                same = np.all(ring.x[iu] == ring.x[iv], axis=-1)   # same sector: fixed to delta
                const = (iu == iv).astype(float)
                code = np.minimum(iu, iv) * N + np.maximum(iu, iv)
                raw.append((A, I, code, same, const))
        free0 = [c[~s] for A, I, c, s, k in raw if A == ()]
        self.var_codes = np.unique(np.concatenate(free0)) if free0 else np.zeros(0, int)
        self.nvar = len(self.var_codes)
        self.blocks = []            # (A, I, Amat, cvec, m)
        for A, I, code, same, const in raw:
            m = len(I)
            if m == 1:
                continue            # a 1x1 block is the diagonal entry 1
            free = ~same
            pos = self._lookup(code[free])
            rows = np.flatnonzero(free.ravel())
            Amat = sp.csr_matrix((np.ones(len(rows)), (rows, pos)), shape=(m * m, self.nvar))
            cvec = np.where(same, const, 0.0).ravel()
            self.blocks.append((A, I, Amat, cvec, m))

    def _lookup(self, codes):
        pos = np.searchsorted(self.var_codes, codes)
        ok = (pos < self.nvar) & (self.var_codes[np.minimum(pos, self.nvar - 1)] == codes)
        assert ok.all(), "a transposed entry fell outside the allowed pattern"
        return pos

    def functional(self, a, b, coef):
        """(c, c0) with sum_k coef_k H[a_k, b_k] = c @ v + c0."""
        ring = self.ring
        a, b, coef = np.asarray(a), np.asarray(b), np.asarray(coef, float)
        same = np.all(ring.x[a] == ring.x[b], axis=1)
        c0 = float(coef[same & (a == b)].sum())
        code = np.minimum(a, b) * ring.N + np.maximum(a, b)
        pos = self._lookup(code[~same])
        c = np.bincount(pos, weights=coef[~same], minlength=self.nvar)
        return c, c0

    def score_functional(self, f):
        """S_f = sum_x <Pi_x psi| H |Pi_{x+f} psi> as (c, c0)."""
        ring = self.ring
        c, c0 = np.zeros(self.nvar), 0.0
        for x, y in ring.steps(f):
            a, b, coef = ring.sector_entry(x, y)
            ci, c0i = self.functional(a, b, coef * math.sqrt(ring.P[x] * ring.P[y]))
            c, c0 = c + ci, c0 + c0i
        return c, c0

    def vector_from_matrix(self, H):
        lo, hi = np.divmod(self.var_codes, self.ring.N)
        return H[lo, hi]

    def min_eigs(self, v):
        """Smallest eigenvalue over all blocks, per station subset."""
        out: dict[tuple, float] = {}
        for A, I, Amat, cvec, m in self.blocks:
            B = (Amat @ v + cvec).reshape(m, m)
            assert np.allclose(B, B.T)
            out[A] = min(out.get(A, np.inf), float(np.linalg.eigvalsh(B)[0]))
        return out


# --------------------------------------------------------------------------
# Solve max c.v + c0 over blocks >= 0 (and optional linear equalities)
# --------------------------------------------------------------------------
def solve(blocks, c, c0=0.0, Leq=None, solver="CLARABEL", label=""):
    nv = len(c)
    v = cp.Variable(nv)
    cons = [cp.reshape(Amat @ v + cvec, (m, m), order="C") >> 0 for Amat, cvec, m in blocks]
    if Leq is not None and Leq.shape[0]:
        cons.append(Leq @ v == 0)
    prob = cp.Problem(cp.Maximize(c @ v + c0), cons)
    if solver == "CLARABEL":
        prob.solve(solver=cp.CLARABEL)
    else:
        prob.solve(solver=cp.SCS, eps=1e-7, max_iters=200000)
    assert prob.status in ("optimal", "optimal_inaccurate"), prob.status
    vv = np.asarray(v.value).ravel()
    # --- a posteriori certificate from the dual matrices
    resid = c.astype(float).copy()
    bound = c0
    for (Amat, cvec, m), con in zip(blocks, cons):
        Y = np.asarray(con.dual_value, float).reshape(m, m)
        Y = (Y + Y.T) / 2
        w, Q = np.linalg.eigh(Y)
        Y = (Q * np.clip(w, 0, None)) @ Q.T          # exact PSD by construction
        resid += Amat.T @ Y.ravel()
        bound += float(Y.ravel() @ cvec)
    if Leq is not None and Leq.shape[0]:
        # any multiplier is valid for an equality; take the least-squares one
        mu = np.linalg.lstsq(Leq.T.toarray(), resid, rcond=None)[0]
        resid = resid - Leq.T @ mu
    cert = bound + float(np.abs(resid).sum())
    primal = float(c @ vv + c0)
    min_eig = min(float(np.linalg.eigvalsh((Amat @ vv + cvec).reshape(m, m))[0])
                  for Amat, cvec, m in blocks)
    eq_res = float(np.abs(Leq @ vv).max()) if (Leq is not None and Leq.shape[0]) else 0.0
    return dict(primal=primal, certified=cert, v=vv, min_eig=min_eig, eq_res=eq_res,
                dual_residual=float(np.abs(resid).sum()), status=prob.status,
                nvar=nv, nblocks=len(blocks), label=label)


def plain_blocks(st: Structure, ppt: bool = True):
    return [(Amat, cvec, m) for A, I, Amat, cvec, m in st.blocks if ppt or A == ()]


# --------------------------------------------------------------------------
# A. Protocol simulations on the balanced triangle
# --------------------------------------------------------------------------
def clock_index(ring: Ring):
    L = 2 * ring.D + 1
    return (ring.x @ (L ** np.arange(ring.n - 1, -1, -1))), L ** ring.n


def moment(phi, f, L, n):
    """sum_x conj(phi[x+f]) phi[x] on an n-clock register with L levels each."""
    T = phi.reshape((L,) * n)
    a, b = T, T
    for axis, s in enumerate(f):
        if s > 0:
            a = np.take(a, range(0, L - s), axis=axis)
            b = np.take(b, range(s, L), axis=axis)
        elif s < 0:
            a = np.take(a, range(-s, L), axis=axis)
            b = np.take(b, range(0, L + s), axis=axis)
    return complex(np.sum(np.conj(b) * a))


def relay_check():
    print("A1. Section 5 relay on the balanced triangle, simulated from its Kraus operators")
    ring = Ring(3, 1)
    cidx, cdim = clock_index(ring)
    M = ring.ceiling(ring.contrast((0, 1)))
    delta = np.array([math.pi / 2, 0.0, 0.0])           # loop sum pi/2
    head = np.array([[ring.loc[s][1] for s in st] for st in ring.states])
    contrasts = [ring.contrast(p) for p in [(0, 1), (1, 2), (2, 0)]]
    flagged = np.zeros(3)
    consistent = 0.0
    complete = np.zeros((ring.N, ring.N), complex)
    kappas, moments = [], []
    for l in itertools.product((0, 1), repeat=3):
        gamma = delta + math.pi * np.array(l)
        kappa = 2 ** -1.5 * np.exp(1j * head @ gamma)     # amplitude on every basis state
        K = np.zeros((cdim, ring.N), complex)
        K[cidx, np.arange(ring.N)] = kappa
        complete += K.conj().T @ K
        phi = K @ ring.psi
        z = np.array([moment(phi, f, 3, 3) for f in contrasts])
        flagged += abs(z)
        # best jointly consistent correction: rotate the three clocks by beta
        grid = np.linspace(0, 2 * math.pi, 1441)
        b0, b1 = np.meshgrid(grid, grid, indexing="ij")     # clock 2 is the phase reference
        total = sum((np.exp(1j * (b0 * f[0] + b1 * f[1])) * zz).real for f, zz in zip(contrasts, z))
        consistent += float(total.max()) / 3
        kappas.append(kappa)
        moments.append(z)
    expect(np.allclose(complete, np.eye(ring.N)), "relay Kraus operators are not complete")
    print(f"   completeness on all 64 basis inputs: ok")
    print(f"   one calibration per pair : {flagged}   paper: sqrt(5)/4 = {math.sqrt(5)/4:.10f}")
    print(f"   jointly consistent, mean : {consistent:.7f}   paper: {math.sqrt(3)/4 + 1/8:.10f}"
          "   (grid search over corrections)")
    expect(np.allclose(flagged, math.sqrt(5) / 4, atol=1e-12), "relay flagged score differs from sqrt(5)/4")
    expect(abs(consistent - (math.sqrt(3) / 4 + 1 / 8)) < 2e-5, "relay consistent score differs from 0.5580127")
    print(f"   ceiling M = {M:.10f}")
    return ring, kappas, moments, contrasts


def relay_as_feasible_point(ring, kappas, moments, contrasts):
    """Turn the relay into the matrix H of Section 9 and feed it to the SDP bookkeeping."""
    st = Structure(ring, [(0, 1), (1, 2)])
    G = np.array(contrasts[:2], float)                    # calibrate pairs (0,1) and (1,2)
    H = np.zeros((ring.N, ring.N), complex)
    for kappa, z in zip(kappas, moments):
        w = np.conj(kappa)
        # branch integral for contrast f is conj(z_f); pick beta with beta.f = its argument
        beta = np.linalg.pinv(G) @ np.angle(np.conj(z[:2]))
        d = np.exp(1j * ring.x @ beta)
        H += np.outer(d * w, np.conj(d * w))
    tot = ring.x.sum(axis=1)
    H = np.where(tot[:, None] == tot[None, :], H, 0).real  # twirl over the common rotation, real part
    for ix in ring.sector.values():
        expect(np.allclose(H[np.ix_(ix, ix)], np.eye(len(ix))), "relay H is not the identity on a sector")
    v = st.vector_from_matrix(H)
    eigs = st.min_eigs(v)
    c1, k1 = st.score_functional(contrasts[0])
    c2, k2 = st.score_functional(contrasts[1])
    s1, s2 = c1 @ v + k1, c2 @ v + k2
    print("A2. The same relay written as the matrix H of Section 9 (checks the SDP conventions)")
    print(f"   smallest eigenvalue per partial transpose: "
          + ", ".join(f"{A or 'none'}: {e:+.2e}" for A, e in eigs.items()))
    print(f"   scores read off H: {s1:.10f}, {s2:.10f}   expected sqrt(5)/4 each")
    expect(min(eigs.values()) > -1e-10, "relay H is not PPT in the SDP bookkeeping")
    expect(abs(s1 - math.sqrt(5) / 4) < 1e-10 and abs(s2 - math.sqrt(5) / 4) < 1e-10,
           "relay scores read off H differ from the direct simulation")
    return st


def one_pair_protocol_check():
    """Theorem 3 on the triangle: stations 0 and 1 keep clocks, station 2 helps."""
    print("A3. Theorem 3 on the balanced triangle: explicit one-way LOCC protocol for the pair (0,1)")
    ring = Ring(3, 1)
    loc = ring.loc                                         # (tail, head)
    li = {s: i for i, s in enumerate(loc)}
    r2 = 1 / math.sqrt(2)

    def bra(d):                                            # 1 x 4 row from a dict on (tail, head)
        row = np.zeros((1, 4), complex)
        for s, val in d.items():
            row[0, li[s]] = val
        return row

    def op(rows):                                          # 3 x 4 map onto the clock ladder
        K = np.zeros((3, 4), complex)
        for level, d in rows.items():
            for s, val in d.items():
                K[level, li[s]] = val
        return K

    helper = {"N0": bra({(0, 0): 1}), "N2": bra({(1, 1): 1}),
              "+": bra({(0, 1): r2, (1, 0): r2}), "-": bra({(0, 1): r2, (1, 0): -r2})}
    total = np.zeros((64, 64), complex)
    Z = 0.0 + 0.0j
    f = (1, -1)
    for o2, K2 in helper.items():
        for sig in (1, -1):
            K0 = r2 * op({0: {(0, 0): 1}, 2: {(1, 1): 1}, 1: {(0, 1): 1, (1, 0): sig}})
            if o2 in "+-":
                s = 1 if o2 == "+" else -1
                main = op({1: {(0, 1): r2, (1, 0): s * sig * r2}, 0: {(0, 0): 1}, 2: {(1, 1): s}})
                junk = op({1: {(0, 1): r2, (1, 0): -s * sig * r2}})
            elif o2 == "N0":
                main = op({0: {(0, 0): 1}, 2: {(1, 1): 1}, 1: {(1, 0): 1}})
                junk = op({1: {(0, 1): 1}})
            else:
                main = op({1: {(0, 1): 1}, 0: {(0, 0): sig}, 2: {(1, 1): 1}})
                junk = op({1: {(1, 0): 1}})
            for K1 in (main, junk):
                K = np.kron(np.kron(K0, K1), K2)            # 9 x 64, stations 0, 1, 2
                total += K.conj().T @ K
                phi = K @ ring.psi
                Z += moment(phi, f, 3, 2)
    M = ring.ceiling(ring.contrast((0, 1)))
    expect(np.allclose(total, np.eye(64)), "one-pair protocol is not trace preserving")
    print(f"   16 product Kraus operators, complete on all 64 inputs: ok")
    print(f"   Z = {Z.real:.10f}{Z.imag:+.1e}i with no per-branch calibration   M = {M:.10f}")
    expect(abs(Z - M) < 1e-12, "one-pair protocol does not reach M")


# --------------------------------------------------------------------------
# B. Semidefinite tests
# --------------------------------------------------------------------------
def two_pair_case(ring: Ring, pairs, label, case, solver="CLARABEL"):
    D = ring.D
    st = Structure(ring, pairs)
    fs = [ring.contrast(p) for p in pairs]
    c, c0 = np.zeros(st.nvar), 0.0
    for f in fs:
        ci, k = st.score_functional(f)
        c, c0 = c + ci, c0 + k
    Msum = sum(ring.ceiling(f) for f in fs)
    res = solve(plain_blocks(st), c, c0, solver=solver, label=label)
    deficit_low = Msum - res["certified"]           # certified lower bound on the deficit
    deficit_at_point = Msum - res["primal"]
    paper = ring.p_min / (64 * D * D)
    ok = deficit_low >= paper - TOL
    feas_tol = 1e-7 if solver == "CLARABEL" else 1e-5     # first-order solver: looser primal point
    note = "" if res["status"] == "optimal" else f"  [solver status: {res['status']}]"
    print(f"   {label:<34} {case:<14} M_g+M_h={Msum:.7f}  max S_g+S_h: {res['primal']:.7f}"
          f" (certified <= {res['certified']:.7f}){note}")
    print(f"   {'':<34} {'':<14} deficit >= {deficit_low:.6f}   paper bound p/(64 D^2) = {paper:.6f}"
          f"   ratio {deficit_low/paper:6.1f}   {'consistent' if ok else 'VIOLATED'}"
          f"   [{res['nvar']} vars, {res['nblocks']} blocks, min eig {res['min_eig']:+.1e}]")
    expect(ok, f"Theorem 5 bound violated for {label} {case}")
    expect(res["min_eig"] > -feas_tol, f"primal point not feasible for {label} {case}")
    expect(deficit_at_point >= deficit_low - 1e-9, "certificate below primal value")
    return res, st


def sanity_cases():
    print("B1. Sanity of the SDP on the balanced triangle")
    ring = Ring(3, 1)
    M = ring.ceiling(ring.contrast((0, 1)))
    pairs = [(0, 1), (1, 2)]
    st = Structure(ring, pairs)
    c, c0 = np.zeros(st.nvar), 0.0
    for p in pairs:
        ci, k = st.score_functional(ring.contrast(p))
        c, c0 = c + ci, c0 + k
    r = solve(plain_blocks(st, ppt=False), c, c0)
    print(f"   two pairs, positivity only (no partial transposes): {r['primal']:.8f}   expected 2M = {2*M:.8f}")
    expect(abs(r["primal"] - 2 * M) < 1e-6, "unrestricted two-pair optimum is not 2M")
    st1 = Structure(ring, [(0, 1)])
    c, c0 = st1.score_functional(ring.contrast((0, 1)))
    r = solve(plain_blocks(st1), c, c0)
    print(f"   one pair, all partial transposes: {r['primal']:.8f} (certified <= {r['certified']:.8f})"
          f"   expected M = {M:.8f}")
    expect(abs(r["primal"] - M) < 1e-6, "one-pair PPT optimum is not M")
    # the symmetry reduction must not change the two-pair optimum
    st_full = Structure(ring, pairs, reduce=False)
    c, c0 = np.zeros(st_full.nvar), 0.0
    for p in pairs:
        ci, k = st_full.score_functional(ring.contrast(p))
        c, c0 = c + ci, c0 + k
    rf = solve(plain_blocks(st_full), c, c0)
    c, c0 = np.zeros(st.nvar), 0.0
    for p in pairs:
        ci, k = st.score_functional(ring.contrast(p))
        c, c0 = c + ci, c0 + k
    rr = solve(plain_blocks(st), c, c0)
    print(f"   two pairs with PPT: {rr['primal']:.8f} with the symmetry reduction ({rr['nvar']} vars), "
          f"{rf['primal']:.8f} without it ({rf['nvar']} vars)")
    expect(abs(rr["primal"] - rf["primal"]) < 1e-6, "symmetry reduction changes the optimum")


def theorem5_cases(run_d2: bool):
    print("B2. Theorem 5: best two-pair score for PPT measurements against p/(64 D^2)")
    base, _ = two_pair_case(Ring(3, 1), [(0, 1), (1, 2)], "triangle, balanced, D=1", "shared vertex")
    rng = np.random.default_rng(20261217)
    for trial in range(3):
        t = rng.uniform(0.45, 1.15, size=3)
        amps = [np.array([math.cos(a), math.sin(a)]) for a in t]
        two_pair_case(Ring(3, 1, amps), [(0, 1), (1, 2)], f"triangle, unbalanced #{trial+1}, D=1", "shared vertex")
    sq = Ring(4, 1)
    two_pair_case(sq, [(0, 1), (1, 2)], "square, balanced, D=1", "shared vertex")
    two_pair_case(sq, [(0, 1), (1, 3)], "square, balanced, D=1", "shared vertex")
    two_pair_case(sq, [(0, 2), (1, 3)], "square, balanced, D=1", "alternating")
    two_pair_case(sq, [(0, 1), (2, 3)], "square, balanced, D=1", "nonalternating")
    t = rng.uniform(0.45, 1.15, size=4)
    amps = [np.array([math.cos(a), math.sin(a)]) for a in t]
    squ = Ring(4, 1, amps)
    two_pair_case(squ, [(0, 2), (1, 3)], "square, unbalanced, D=1", "alternating")
    two_pair_case(squ, [(0, 1), (2, 3)], "square, unbalanced, D=1", "nonalternating")
    if run_d2:
        print("   (next case uses the first-order solver SCS; its primal point is approximate, the bound is still certified)")
        two_pair_case(Ring(3, 2), [(0, 1), (1, 2)], "triangle, balanced, D=2", "shared vertex", solver="SCS")
    return base


def three_pair_case(two_pair_best=None):
    print("B3. Section 11: mean of three separately calibrated scores on the balanced triangle")
    ring = Ring(3, 1)
    M = ring.ceiling(ring.contrast((0, 1)))
    paper = M * math.cos(math.pi / 16)
    st = Structure(ring, [(0, 1), (1, 2)])       # any two contrasts span the same lattice
    nv = st.nvar
    contrasts = [ring.contrast(p) for p in [(0, 1), (1, 2), (2, 0)]]
    # copy m of H is calibrated for the two contrasts in holds[m]
    holds = [(0, 1), (0, 2), (1, 2)]
    blocks = []
    for m in range(3):
        for Amat, cvec, mm in plain_blocks(st):
            big = sp.hstack([sp.csr_matrix((mm * mm, nv))] * m + [Amat]
                            + [sp.csr_matrix((mm * mm, nv))] * (2 - m)).tocsr()
            blocks.append((big, cvec, mm))

    def embed(cvec, m):
        out = np.zeros(3 * nv)
        out[m * nv:(m + 1) * nv] = cvec
        return out

    results = {}
    for mode in ("weak", "strong"):
        rows, obj, obj0 = [], np.zeros(3 * nv), 0.0
        for j, f in enumerate(contrasts):
            m1, m2 = [m for m in range(3) if j in holds[m]]
            cj, kj = st.score_functional(f)
            obj += (embed(cj, m1) + embed(cj, m2)) / 6        # mean of 3 scores, each read from both copies
            obj0 += kj / 3
            if mode == "weak":
                # exactly what Section 11 uses: the calibrated entries between normalised sectors
                for x, y in ring.steps(f):
                    cx, _ = st.functional(*ring.sector_entry(x, y))
                    rows.append(embed(cx, m1) - embed(cx, m2))
            else:
                # every entry whose displacement is a multiple of the contrast
                lo, hi = np.divmod(st.var_codes, ring.N)
                d = ring.x[hi] - ring.x[lo]
                fv = np.array(f)
                nz = np.flatnonzero(fv)[0]
                mult = d[:, nz] / fv[nz]
                par = np.all(d == np.outer(mult, fv), axis=1)
                for k in np.flatnonzero(par):
                    row = np.zeros(3 * nv)
                    row[m1 * nv + k], row[m2 * nv + k] = 1, -1
                    rows.append(row)
        Leq = sp.csr_matrix(np.array(rows))
        r = solve(blocks, obj, obj0, Leq=Leq, label=mode)
        results[mode] = r
        print(f"   linking = {mode:<6} ({Leq.shape[0]:4d} equalities): max mean score {r['primal']:.8f}"
              f"  (certified <= {r['certified']:.8f})   [{r['nvar']} vars,"
              f" min eig {r['min_eig']:+.1e}, eq residual {r['eq_res']:.1e}]")
        expect(r["certified"] <= paper + TOL, f"Section 11 bound exceeded with {mode} linking")
        expect(r["min_eig"] > -1e-7 and r["eq_res"] < 1e-7, f"primal point infeasible ({mode})")
    print(f"   paper: M cos(pi/16) = {paper:.8f}      relay (achievable) = {math.sqrt(5)/4:.8f}"
          f"      ceiling M = {M:.8f}")
    if two_pair_best is not None:
        half = two_pair_best["certified"] / 2
        print(f"   half the two-pair optimum of B2 = {half:.8f}: the mean of three scores is the mean over the"
              " three choices of two pairs, so it cannot exceed this")
        expect(results["weak"]["certified"] <= half + TOL, "three-pair relaxation above half the two-pair optimum")
    expect(results["strong"]["primal"] >= math.sqrt(5) / 4 - 1e-6, "relaxation below an achievable score")
    expect(results["strong"]["primal"] <= results["weak"]["primal"] + 1e-6, "strong linking above weak linking")

    # the intermediate inequalities of Section 11 at the weak-linking optimum
    v = results["weak"]["v"]
    O = (1, 1, 1)
    occ_sector = lambda occ: tuple(int(t) for t in ring.x[ring.config_index[occ]])
    U = [occ_sector(tuple(int(i == j) for i in range(3))) for j in range(3)]
    V = [occ_sector(tuple(int(i != j) for i in range(3))) for j in range(3)]

    def angle(x, y, m):
        cx, k = st.functional(*ring.sector_entry(x, y))
        val = float(cx @ v[m * nv:(m + 1) * nv] + k)
        return min(math.acos(max(-1.0, min(1.0, val))), math.pi / 2)

    central, outer = [], []
    for j in range(3):
        m1 = [m for m in range(3) if j in holds[m]][0]
        i, k = [t for t in range(3) if t != j]
        central += [angle(O, U[j], m1), angle(V[j], O, m1)]
        outer += [angle(U[i], V[k], m1), angle(U[k], V[i], m1)]
    a, b = float(np.mean(central)), float(np.mean(outer))
    print(f"   at the weak optimum: mean central angle a = {a:.6f}, mean outer angle b = {b:.6f}")
    print(f"   6a+2b = {6*a+2*b:.6f}, 2a+6b = {2*a+6*b:.6f}, both should be >= pi/2 = {math.pi/2:.6f}")
    expect(6 * a + 2 * b >= math.pi / 2 - 1e-5 and 2 * a + 6 * b >= math.pi / 2 - 1e-5,
           "averaged angle inequalities of Section 11 fail at the optimum")
    return results


def main():
    run_d2 = "--d2" in sys.argv
    print(f"python {sys.version.split()[0]}, numpy {np.__version__}, cvxpy {cp.__version__}\n")
    ring, kappas, moments, contrasts = relay_check()
    relay_as_feasible_point(ring, kappas, moments, contrasts)
    one_pair_protocol_check()
    print()
    sanity_cases()
    print()
    base = theorem5_cases(run_d2)
    print()
    three_pair_case(base)
    print()
    if FAILURES:
        print(f"{len(FAILURES)} CHECK(S) FAILED")
        for msg in FAILURES:
            print("  -", msg)
        sys.exit(1)
    print("All independent checks passed.")


if __name__ == "__main__":
    main()
