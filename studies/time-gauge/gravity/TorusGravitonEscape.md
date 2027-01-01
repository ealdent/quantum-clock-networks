# Occupation escape for the nonlinear torus vacuum

Import `TorusGravitonEscape` and open `ADM.Quantum.Osgood.Pair.Escape`.
The first module imports `TorusGravitonLocal`. The evolving vector is the
actual neutral state
\[
    x_h(t)=\mathrm{clockU}\,(\mathrm{atPlanck}\ \beta\ h)\,\rho\,w\,t\,\Omega.
\]
Here `w : Window u a` is the chosen atlas window, `Matched s β` fixes the
travelling-mode widths and `ρ : TorusQuantum.Width` is any fixed shear width.
The result holds uniformly for \(0<\delta\le |t|\le a\) as \(h\downarrow0\).

## What escapes

`project A` multiplies the occupation coordinates by the indicator of \(A\).
`project_apply`, `project_inner`, `project_idem` and `project_le` verify the
coordinate action, symmetry, idempotence and contractivity on the neutral
Hilbert space. The norm squared after projection is the probability of \(A\).

For every fixed \(N\), `escape` and `phase_escape` give
\[
   \sup_{\delta\le |t|\le a,\ |z|=1}
       \|P_N z x_h(t)\|\longrightarrow 0,\qquad
   P_N=\mathrm{project}\{\mu:\#\operatorname{supp}\mu\le N\}.
\]
The Lean statement uses uniform eventual inequalities, so it also handles
empty time windows. `few N` counts distinct occupied labels, including
shears and both travelling signs. It puts no bound on multiplicity.
In particular the following probabilities vanish uniformly.

* `moving_sites` allows all five shears and both signs of any set of
  at most \(N\) wave sites, even if the set varies with \(h,t\). All other
  sites are in the vacuum. The union of these supports lies in `few (5+2*N)`.
  `finite_sites` specializes to a fixed set.
* `finite_particles` includes every occupation with at most \(N\) particles
  in total. The occupied modes can move arbitrarily far out in frequency.

## Why local information suffices

Let \(D_{i,M}=\mathrm{down}\ i\ M\) lower a matched pair at site \(i\) with
occupation cutoff \(M\). For \(Q_{N,i}\) project onto `source N i`, the
occupations with at most \(N+2\) distinct labels containing the left mode
of \(i\). Removing the pair can erase at most two labels, hence `down_source`
and `source_mass` give, for every finite site set \(S\),
\[
 P_ND_{i,M}=P_ND_{i,M} Q_{N,i},\qquad
 \sum_{i\in S}\|Q_{N,i}x\|^2\le (N+2)\|x\|^2 .
\]
The second bound counts the left labels present in each occupation. Since
the lowering operator is a contraction, `sparse_test` yields
\[
 |z_i|\|P_N x\|\le \|(D_{i,M}-z_i)x\|+\|Q_{N,i}x\|.
\]

Take \(z_i=v(k_i,t)\), where \(k_i=(-4/c)e^{-s}\,\mathrm{siteFreq}(i)\).
The bound \(|v(k,t)+\tanh t|\le2/|k|\) gives
\(|z_i|\ge b=\sinh(\delta)/(2\cosh a)>0\) whenever \(|k_i|\ge2/b\)
(`wave_floor`). `many` supplies arbitrarily many such sites along one
lattice axis. For a desired error \(\varepsilon>0\), first choose a finite
set \(S\) with \(|S|(b\varepsilon/2)^2>N+2\).
For each of these fixed sites, `approximate` uses `down_limit` and
\(\max_{|t|\le a}|v(k_i,t)|<1\) to choose a finite cutoff giving
residual at most \(b\varepsilon/2\) for all sufficiently small \(h\).
Intersecting these finitely many conditions makes the estimate simultaneous.
If \(\|P_Nx_h(t)\|\ge\varepsilon\), each source contributes at least
\((b\varepsilon/2)^2\), contradicting the counting bound for a unit state
(`sparse_bound`). This argument needs neither an independent-pair law nor
a uniform approximation theorem over all frequencies.

## Hilbert-space and measurement consequences

`weak_zero` follows by approximating each test vector in particle number.
`compact_weak_zero` is uniform on compact families of test vectors.
`compact_zero` gives \(\|A z x_h(t)\|\to0\) for every fixed compact
complex-linear operator from the neutral space into a complex Hilbert space.
`distances` gives
\[
 \|y-zx_h(t)\|^2=\|y\|^2+1+o(1)
\]
uniformly on compact sets of \(y\) and for arbitrary unit phases. In
particular `no_strong_limit` excludes a norm limit even along subsequences
with moving times in this window and changing overall phases.
`coordinate_zero` and `no_probability_limit` exclude any normalized
countably additive occupation table as the pointwise probability limit.
Indeed every individual occupation probability goes to zero.

The evolving state has unit norm for each \(h\). Local measurements can
still have nonzero limits. This obstruction concerns the stated neutral
Fock representation. It gives no rate in \(h\), no result for a growing
particle cutoff or times approaching zero, and no exclusion of limits
in other representations.
