# Tapered phase estimates on a fixed travelling pair

Import `TorusGravitonEdge` and open `ADM.Quantum.Osgood.Pair.Edge`.
`TorusGravitonEdgeBase` defines `taper`, `moment`, `shift` and `diag`.
The operator proof uses `TorusGravitonShift`, `TorusGravitonSampleEffects`
and `TorusGravitonFidelityColumn`.

Fix a site \(i\) and a unit vector \(x\) of the full neutral Hilbert space.
Write \(X_{nm}=\langle x,E^i_{nm}x\rangle\) for its pair table,
\(p_n=\operatorname{Re}X_{nn}\), \(f_n=(L-n)_+/L\) for an integer \(L>0\),
and
\[
  S=\sum_{n<L} f_n E^i_{n,n+1},\qquad
  D=\sum_{n<L} f_n E^i_{nn},\qquad
  M_d=\sum_{n<L} f_n X_{n,n+d}.
\]
Then \(M_1=\langle x,Sx\rangle\) and
\(M_0=\operatorname{Re}\langle x,Dx\rangle\in[0,1]\).
For any \(|z|=1\) define \(\eta=1-\operatorname{Re}(\bar z M_1)\).
The estimates used for phase transport are

| Theorem | Bound |
| --- | --- |
| `phase_loss`, `phase_residual` | \(0\le\eta,\quad \|(S-z)x\|^2\le 2\eta\) |
| `phase_square` | \(\left\lvert \langle x,S^2 x\rangle-2z M_1+z^2\right\rvert\le 2\eta\) |
| `moment_loss` | \(\sum_{n=0}^L(n/L)p_n\le 1-M_0\) |
| `weighted_entries_step` | \(\sum_{n<L}((n+1)/L)\lvert X_{n,n+d}\rvert\le 1-M_0+1/(2L)\) for \(d\ge1\) |
| `moment_square_bound` | \(\left\lvert M_2-\langle x,S^2x\rangle\right\rvert\le 1-M_0+1/(2L)\) |
| `absorb_diag` | \(1-M_0\le\eta+1/(2L)\) |
| `moment_square_phase` | \(\left\lvert M_2-\langle x,S^2x\rangle\right\rvert\le\eta+1/L\) |
| `moment_centered` | \(\left\lvert M_2-2zM_1+z^2\right\rvert\le3\eta+1/L\) |

The Lean arguments to `absorb_diag`, `moment_square_phase` and
`moment_centered` are `i L hx hz` with `hx : ‖x‖ = 1` and `hz : ‖z‖ = 1`.
The first two use `⟪x,shift i L x⟫_ℂ` directly. `moment_centered`
uses `moment L 1 (unitEntry i x.val)`. `diag_ev` uses `Sample.ev` and
also gives the unnormalised upper bound \(\|x\|^2\).

## Proof

`entry_inner` writes \(X\) as the Gram table of \(E^i_{0n}x\). By
`entry_nonneg`, `entry_am` and `entry_sum`, \(p_n\ge0\),
\(|X_{nm}|\le(p_n+p_m)/2\) and each partial diagonal sum is at most one.
No assumption puts the vector entirely in the subspace of equally
occupied pairs, so missing mass is retained in \(1-M_0\).

`shift_input` computes \(S^*S\) exactly. The squared weights \(f_n^2\le1\)
give `shift_norm`. In `contraction_center` the centered second moment
is the inner product of the two residuals \((S^*-\bar z)x\) and
\((S-z)x\). Each has squared norm at most \(2\eta\). This proves
`phase_square` without assuming that the shift is normal.

The taper advances by at most \(1/L\) per step. Applying the entry bound
on the first upper diagonal gives \(|M_1|\le M_0+1/(2L)\).
The exact coefficient in \(M_2-\langle x,S^2 x\rangle\) is
\(f_n(1-f_{n+1})\). On the second upper diagonal, the \(p_n\) half of
the entry estimate may cost \(1/L\) beyond \(1-f_n\), while the
\(p_{n+2}\) half has \(1-f_{n+1}\le1-f_{n+2}\). This gives the same
\(1/(2L)\) error. Triangle inequalities then yield the final two bounds.

For distinct sites, `shift_commute`, `shift_commute_adjoint`,
`diag_commute` and `diag_shift_commute` allow different cutoffs at the
two sites. All bounds are on the actual neutral operators and apply
to arbitrary spectator correlations. They are fixed-time inequalities.
Dynamical control of \(\eta\) and inference of the endpoints require
separate arguments.
