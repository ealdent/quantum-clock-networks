# A unitary propagator from agreement at bounded particle number

Import `TorusUnitaryCoreUnique`. This is an abstract result used in the
[active-wave limit](TorusQuadraticLocal.md). Write \(G_i(t)=-i\kappa_i H_i(t)\)
for the generators of bounded Hamiltonian paths on one Hilbert space.
Fix a compact time window. Suppose the union of the levels \(D_n\) is
dense and there are comparison operators \(G_n^0(t)\) satisfying
\[
 x\in D_n\implies G_n^0(t)x\in D_{n+2},\qquad
 \|G_n^0(t)x\|\le C(n+1)\|x\|.
\]
Only the values on \(D_n\) matter. On each fixed level assume
\(\|(G_i-G_n^0)(t)x\|\le\varepsilon\|x\|\) eventually in the index filter,
uniformly over that level and the window (`Core.Scale`, `Core.Agrees`).
There is no assumption that an evolving state stays in a level.

**Result.** For any nontrivial index filter, `Core.build` constructs an
exact two-time unitary propagator with uniform strong convergence on the
window. `Core.compare` proves that an independent family with the same
finite-level comparison converges to that very propagator, even if
its indices or its filter differ. There is no convergence assumption
on the operator norms away from fixed levels.

## Why a common short time exists

Differentiate the propagator at its *initial* endpoint, keeping the
final endpoint fixed. For \(x\in D_n\),
\[
 \partial_r(U_i(r,t)-U_j(r,t))x
 =-(U_i(r,t)-U_j(r,t))G_n^0(r)x + e(r).
\]
Two almost equal generators on this input control \(e\) by unitarity.
The next comparison is on a vector of level \(n+2\), even when the
propagated vector has no finite particle bound.

For any fixed \(k,n\), \(M\ge C(n+2k+1)\), and \(\eta>0\),
`Core.iterate` gives, eventually in the product filter,
\[
 \|(U_i(s,t)-U_j(s,t))x\|
 \le \left(2\frac{(M|t-s|)^k}{k!}+\eta\right)\|x\|,
 \qquad |t-s|\le1.
\]
At each depth the proof asks for a smaller generator error, so this is
a fixed-depth estimate. `Core.integrate_step` uses a differentiable
scalar upper bound starting at zero and works for both endpoint orders.

Choose \(k\ge n+1\), \(M=C(n+2k+1)\le 3Ck\).
Since \(k^k/k!\le e^k\), the first term is at most \(2^{1-k}\) whenever
\(|t-s|\le\min(1,(6Ce)^{-1})\). This radius is independent of \(n\).
Choose \(k\) first and then take the approximation indices large enough.
Density gives the same Cauchy property on every vector. The
[patching argument](TorusUnitaryPatch.md) propagates it across the window
and obtains the inverse from the same convergence in the reverse
direction. Comparing two systems uses the union of their index types
with both filters, followed by uniqueness of the limit on one side.

This argument alone identifies the limit of propagators. Domains and
the differential equation for an unbounded instantaneous Hamiltonian
require additional information about the model.
