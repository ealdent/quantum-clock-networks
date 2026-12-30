# Linear response at an isotropic torus center

Import `TorusLinearCenter` and open `ADM.Quantum.TorusAtlas`. Take `u : Atlas s c`
and `hr : Ball s u.t (r,0,0)`. The reference scale `s` and evaluation scale
`r` may differ. Both input directions `q p : Coord` may have infinite support.

Write \(d(t)=(r,tq,tp)\), \(\kappa=-4/c\), and \(j=\mathrm{idx}\ i\ k\).
The physical wave amplitudes \(Q_j,P_j\) are `LatticeAtlas.coefficient` applied
to `q.2` and `p.2` at \(j\). Each includes its envelope once. A `wave i k`
test has unit physical amplitude. Set \(K_j=\mathrm{TensorForm.K}\ j\).

| Theorem under `Atlas` | Derivative at \(t=0\) along \(d(t)\) |
| --- | --- |
| `linear_velocity_wave` | \(\kappa\,2e^{-3r}P_j\) |
| `linear_force_wave` | \(-\kappa\,e^r K_j^2 Q_j/2\) |
| `linear_velocity_shear` | \(\kappa\,2e^{-3r}p_\mathrm{hom}(g)\) |
| `linear_force_shear` | \(0\) |

`origin_velocity` and `origin_force` give zero at the center for every test.
`linear_response` differentiates the joint pairing
\(V_{d(t)}(y)-F_{d(t)}(x)\) for arbitrary bounded tests \(x,y\).
`center_hessian_series` proves unconditional summation over polarized sites,
with both quadratures per site and the five shear momenta accounted for separately.

## Proof

1. `TorusLinearCenterEnergy` removes uniform shear from the spatial gradient.
   The orthonormal shear basis adds only \(e^{-3r}\|p_\mathrm{hom}\|_2^2\)
   to the quadratic energy. Polarization yields the factor two.
2. `TorusLinearCenterJets` identifies each cutoff along a ray near zero with
   a finite chart centered at \(r\). Its exact factorization gives zero first
   derivative. `LatticeChart.second_limit` and `TorusModuli.Chart.quadratic_limit`
   identify the diagonal Hessian, then symmetry gives the mixed entries.
3. `TorusLinearCenterLimit` evaluates `Atlas.H_jets` at orders one and two.
   Operator-norm convergence handles arbitrary bounded inputs even when their
   finite sections fail to converge in the input norm. Each finite chart
   needs only its own local radius.
4. `TorusLinearCenter` uses the fact that a fixed wave test stabilizes once its
   site is retained. Every section retains the shears. The canonical definitions
   multiply the momentum derivative by \(\kappa\) and the position derivative by
   \(-\kappa\).

These are fixed-scale derivatives of tested Hamiltonian rates. They do not
establish an evolution in the input norm or propagation of quantum states.
