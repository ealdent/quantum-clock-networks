# A relational measurement that survives every finite correction

Can the two-state clock of [ExpandingTest](ExpandingTest.md) survive the local Einstein–scalar constraints beyond the leading limit? For the ordering, chart and boundary data below, **yes in the formal large-volume theory**. For every prescribed order we construct two corrected waves, recover the same two-dimensional Gaussian state from their superposition and bound the error for all local constraints. This leaves the probability law at generic finite spatial volume open.

Start with [the extension theorem](ALL-ORDERS.md). In Lean, import `OrderFamilyDetector`. The principal namespace is `ADM.Quantum.Response.Order.Family.Lifted`. The expression `Lifted B` contains two compatible sequences of corrected waves for a fixed theory and branch. `inhabited_lift` proves such a pair exists.

## Why the leading clock is admissible

The vacuum uses the constant wave 1, read at index zero. The second leading datum is built from the [geometric clock](ShapeTime.md). Set
\[
 D=P^{ij}q_{ik}q_{j\ell}P^{k\ell},\quad u=D^{1/4},\quad
 Y=D/v^2,\quad T=-\log Y/(4\lambda).
\]
Here \(P^{ij}\) is the metric variation of the integrated gravitational Chern–Simons label. The regular chart requires \(D>0\) everywhere. With \(j\) a nonnegative integer and \(N\) any prescribed smooth lapse, define a single local integral
\[
 J_j(N)=I[N v\phi Y^j].
\]
The sequence \(J_j(1)\) is spatially invariant. Its base grade is \(12j-3\) and its scalar degree is 1. At leading order the normal \(A_N\) applied to \(J_j(1)\) gives
\[
   [m+i\lambda(4j-1)]J_j(N).
\]
The unique complex zero of the coefficient is \(\alpha=1/4+im/(4\lambda)\), giving the sector offset \(-m\). At that exponent,
\[
 J_\alpha(1)=I[u\,\sigma\phi\,e^{-imT}],\qquad
 J_\alpha(1)(z_t)=e^{-imt/\lambda}J_\alpha(1)(z).
\]
[ShapePower](ShapePower.lean), [ShapeSector](ShapeSector.lean) and [MellinClockOrbit](MellinClockOrbit.lean) verify the formulas. [ShapeSectorFaithful](ShapeSectorFaithful.lean) shows that the specialization retains all smooth smearings and higher powers cannot remove a nonzero leading term. The local lapse equations select the exponent within this single-insertion family. Neither the chart nor the preparation is forced.

[OrderFamilyVacuum](OrderFamilyVacuum.lean) and [OrderFamilyVacuumExcited](OrderFamilyVacuumExcited.lean) also admit a polynomial of the gravitational Chern–Simons integral multiplying either initial datum. The proof constructs the new corrections after choosing the polynomial. Multiplication by the same function at every subsequent order would require an additional commutation property.

## Passing back to the original wave domain

The complex power lies outside the original polynomial domain. [ShapeTower](ShapeTower.lean) works with finite sums of sequences \(f(j)I[A Y^{j-k}]w\), where \(w\) is a polynomial wave, \(A\) a local field and \(f\) a complex polynomial vanishing at the nonnegative integers below \(k\). The mixed Hessian and its commutators with the phase multipliers preserve this family. [MellinGlobal](MellinGlobal.lean) constructs one sequence of ordinary polynomials approaching \(y^\alpha\) with **all fixed Euler derivatives** on each compact subinterval of \(y>0\). [MomentRead](MomentRead.lean) proves that its coefficients applied to a sequence give \(f(\alpha) I[A Y^{\alpha-k}]w\). The shifted-index null subspace goes to zero. [MellinCov](MellinCov.lean) proves the rotation rule on the entire sector, including all corrections.

For a fixed truncation \(i\) and fixed raw amplitudes \(b_0,d_0\), `trial` applies two cutoffs. One replaces the complex power, the other replaces \(e^F\) by its Taylor polynomial. [MomentGraphProduct](MomentGraphProduct.lean) allows both indices to tend independently to infinity. The equal-index sequence of ordinary polynomial waves works for all the tests below.

* `trial_spatial` gives exact spatial invariance at every cutoff, even outside the regular chart.
* `trial_graph` in [OrderFamilyGraph](OrderFamilyGraph.lean) proves pointwise convergence after any fixed finite word of the original \(H,D\), including the empty word, at each regular configuration. Write \(W_i[L](z)\) for that limit after applying the word \(L\) and \(\Psi_i=W_i[1]\) for the empty word.
* `residual` in [OrderFamilyResidual](OrderFamilyResidual.lean) gives, for **every nonempty** fixed word of constraints of this theory, including every single proper lapse,
\[
      |W_i[L](z_t)| \le C\,e^{-(i+2)t/3}\quad\text{for sufficiently large }t .
\]
  The constant and threshold can depend on the geometry, the word, \(i\) and the amplitudes. The estimate includes the full phase because \(|e^{F(z_t)}|\) is constant on each such ray.

The ordinary polynomial limit is taken at fixed \(i,z\) before the large-volume limit. Limits after the operators have acted are part of the construction. The [failure of closability](GRAPH.md) makes it unsafe to infer them just from a limiting function in a configuration \(L^2\) space.

## Recovering amplitudes without access to the two summands

Fix \(m>0\). Using only the superposition \(\Psi_i\) and the known branch, put
\[
 w(t)=e^{-F(z_t)}\Psi_i(z_t),\qquad r(t)=e^{imt/\lambda},\qquad \Delta=\pi\lambda/m.
\]
[OrderFamilyRecover](OrderFamilyRecover.lean) proves \(r(t)(w(t)-b_0)\to d_0 J_\alpha(1)(z)\). The two samples at \(t,t+\Delta\) therefore give
\[
 \frac{w(t)+w(t+\Delta)}2\longrightarrow b_0,\qquad
 r(t)\frac{w(t)-w(t+\Delta)}2\longrightarrow d_0 J_\alpha(1)(z).
\]
The same formula holds for all truncations \(i\). This is a reconstruction of wave functions. It does not presume an experimental measurement of two complex amplitudes from one specimen.

For a scalar Gaussian coordinate \(h\), use \(\phi=(2m)^{-1/2}\nu h\) with \(\nu=1/\sigma\). Adding the recovered terms determines a unique polynomial of \(h\). Its squared Gaussian norm is \(|b_0|^2+|d_0|^2 \mathcal N^2\), where
\(\mathcal N=\sqrt{I[u^2]/(2m)}\) is positive and constant on the conformal orbit. Thus the coefficients \((b_0,d_0\mathcal N)\) give an isometric two-state representation of this boundary data on a fixed orbit. [MellinBoundary](MellinBoundary.lean) verifies both limiting constraints. [MellinBoundaryWave](MellinBoundaryWave.lean) also proves convergence in the Gaussian norm of the **leading** polynomial approximations.

Prepare the fixed coefficients \((b_0,d_0)=(1,e^{im\tau}/\mathcal N)\), up to overall normalization. At the geometry with \(T=s\) the [detector theorem](OrderFamilyDetector.lean) gives
\[
 \Pr_\tau(+\mid T=s)=\tfrac12[1+\cos(m(\tau-s))].
\]
At preparation phase zero the detector fires with certainty at \(s=0\) and never at \(s=\pi/m\). This is the Gaussian measurement on the state recovered from the corrected wave. The probability remains periodic, and says nothing about how often the clock reaches either reading. There is no probability measure over conformal shapes here. Changing the reference shape in general changes \(\mathcal N\). Neither Gaussian norm control of the higher corrections nor convergence of the formal series is used.
