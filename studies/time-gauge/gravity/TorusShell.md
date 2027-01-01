# The sharp range of raw Husimi tracking

Import `TorusShell`. All results below are in `ADM.Quantum.AntiWick.Infinite.Shell`. The proof uses `TorusPacket` and the existing infinite-dimensional anti-Wick realization.

## Which measurement is being bounded?

Write \(h=\hbar>0\). For a unit vector in the closed zero-momentum subspace, `sample x h` is the pushforward of
\[
  |\operatorname{analyze}(x)(y)|^2\,d\operatorname{law}(y)
\]
by \(y\mapsto\sqrt h\, y\). Here `law` is the product of normalized complex Gaussians \(e^{-|y|^2}d^2y/\pi\). `sample_probability` proves normalization. `sample_real` identifies event mass with `physical`, which is exactly `Packet.husimi` of the indicator. Only the reference measure factorizes. The state can have entangled modes, infinite particle support and arbitrary number fluctuations.

At a wave site \(i\) let
\[
 \nu_i=|k_i|_1+|k_i|_2,\quad e_i=e^{-\nu_i},\quad
 w_i=\text{frame width},\quad s_i=\max(w_i,w_i^{-1}).
\]
The two real standing blocks `Clip.rawQ b ρ 1` and `Clip.rawP b ρ 1` applied to the sampled labels are already divided by \(e_i\). The physical clipping radius \(b_i=a e_i\) therefore has chart radius \(a\). `confined_iff` tests both raw blocks in their identity disks of radius \(a/2\), together with all five shear position and momentum coordinates. `confined_all` agrees with `Clip.interior`.

`orbitTest b ρ T R q p` asks whether **one** real translation vector works for both blocks at every site in \(T\), with error at most \(R\) in chart units. Shears are included without rotation. The angles are `LocalHessian.phase`, and the action is `Clip.spin`. `orbit_turn` proves invariance under the actual circular translation generators. `orbit_meas` proves measurability even for infinitely many sites, by projecting closed sets over compact balls and taking a countable union. For finite sections this event is exactly the common-orbit error test at threshold \(R/a\) in clipping-radius units.

## A sharp product bound with spectator-dependent centers

`selected` takes the momentum block if \(w_i\ge1\), and the position block otherwise. For arbitrary fixed standing targets \(d_i\), nonnegative normalized radii \(R_i\), and any finite set \(S\), `husimi_bound` gives
\[
 \Pr\bigl\{\forall i\in S,\ |\operatorname{selected}_i-d_i|\le R_i\bigr\}
 \le \prod_{i\in S}
 \left(1-\exp\!\left[-\frac{(R_i e_i)^2}{h\,s_i^2}\right]\right).
\]
This includes (A) with physical radius \(R_i e_i\). The proof works inside the complex Gaussian representation.

1. `disk_mass` integrates the normalized Gaussian on a complex disk. `offdiag` and `poly_order` use angular orthogonality and monotonicity of radial moments. The fraction of a polynomial's Gaussian mass in a centered smaller disk cannot exceed the corresponding Gaussian fraction relative to a larger disk.
2. Moving a disk centered at \(c\) to zero multiplies the translated polynomial by \(\exp(-\bar c z)\), apart from a constant in the squared density. `displaced_order` passes to this entire function by polynomial approximations on compact disks. Taking the outer radius to infinity proves `planar`, with sharp one-mode constant \(1-e^{-r^2}\).
3. `resample` replaces one positive circular label by a fresh Gaussian while keeping all spectators. `slice` applies `planar` conditionally to polynomial sections. `conditional` extends the inequality by continuity of the bounded event operator and density of finite occupation sums. `product` iterates the estimate on distinct coordinates for every full Fock vector. Each center may depend jointly on all unselected labels.
4. `selected_sq` proves that after conditioning on the negative circular label \(y_i^-\), the squared error is exactly
   \[
       \left(\frac{\sqrt h\,s_i}{e_i}\right)^2
       |y_i^+-c_i(y_i^-)|^2 .
   \]
   For a zero target the center is \(+\overline{y_i^-}\) for momentum and \(-\overline{y_i^-}\) for position. This step keeps the original chart's normalization and both phase conventions.

## Equality at the leading cutoff

`outer` constructs \(\lfloor n/8\rfloor^2\) distinct polarized sites with \(n-2<\nu_i\le n\). For each transverse pair of positive integers through \(\lfloor n/8\rfloor\), choose the largest admissible nonnegative first coordinate. Each unit step changes the cost by at most two. A single polarization suffices.

Suppose \(n\ge \tfrac12\log(1/h)-C\). Define
\[
 q(C,R)=1-\exp[-R^2 e^{2(C+2)}] < 1 .
\]
`critical` bounds any event forcing the selected outer blocks into fixed radius-\(R\) disks by \(q(C,R)^{\lfloor n/8\rfloor^2}\). `critical_confined` uses \(R=a/2\). `critical_orbit` uses \(R=(M+1/4)a\) when the reference blocks have chart norm at most \(a/4\), since rotations preserve these norms. `escape_uniform` proves both probabilities tend to zero, uniformly over all normalized neutral vectors, frames, shear widths and permitted references, even when chosen separately at every \(h\).

At **fixed** \(h>0\), `raw_escape` gives almost-sure divergence of the squared selected error along the cofinite filter for any fixed target profile. `confined_finite` implies only finitely many sites have both raw blocks in the identity disks almost surely. The proof uses a summable envelope and the first Borel–Cantelli bound.

## Exactly which growing sections can track?

For a family of finite sections \(J_h\), `Criterion` is the condition
\[
 \forall\eta>0,\qquad
 \sum_{i\in J_h}\exp\!\left[-\frac{\eta e_i^2}{h\,s_i^2}\right]
 \longrightarrow 0 .
\]
For every fixed \(a>0\), replacing \(e_i\) by \(b_i=a e_i\) only rescales the parameter, as in `Criterion.scales` and condition (B). `Tracks` means the common-orbit test has probability tending to one at every fixed positive error threshold. `Fading` requires uniformly bounded reference blocks becoming uniformly small outside finite sets. It makes no assumption about the rate of that decay.

**Necessity.** `Tracks.necessary` applies to any normalized physical states and even \(h\)-dependent arbitrary widths. On high modes use a margin as small as the tracking threshold, then bound the product by the exponential of minus the sum. On each of the finitely many remaining modes, a coarse test forces the individual exponential to vanish for one positive exponent. Comparing with a positive integer power gives the same for every exponent. This last step (`finite_loss`) avoids any growth assumption on the widths.

**Attainability.** Fix the frame and a paired-charge-balanced label whose decoded normalized wave blocks fade. `calibrated_iff` constructs **one** `Packet.Initialized` family, chosen before the growing sets, that tracks precisely those sections satisfying the criterion. `possible_iff` states the equivalent existence criterion among *all* normalized neutral states. The construction uses actual projected coherent states on finite sections, embedded with all remaining oscillators present.

- `weighted_grid` approximates the prescribed complex phases and amplitudes to site-dependent tolerances by rational intensities with zero total charge. Only the three coordinate axes need absorb the charge correction.
- `calibrate` chooses a single diagonal family with shrinking calibrated tolerances, exhaustive active supports and \(h\log(\text{projection success})\to0\). `Calibrated.initialized` supplies the original product-topology initialization.
- `Vacant.marginal` and `spare` prove that an unused oscillator still has its exact Gaussian marginal after projection. `transfer` needs only a union bound on these tails. For tracking radius \(R\) the extra failure probability is bounded by twice the criterion sum at \(\eta=(R/4)^2\). The reference becomes small on the unused sites, so the very same translation selected for the prepared modes works there.

The existence construction does not assert this sharp tracking law for `Packet.Fixed.packet`, the projection of a single fixed infinite coherent label. In particular it does not use an assumed estimate on the charge probabilities of that label.

## The double-logarithmic correction

For \(n_h\to\infty\), let \(J_h=\{i:\nu_i\le n_h\}\). `critical_ratio` proves the criterion forces
\[
 \frac{e^{-2 n_h}}{h\log(2+n_h)} \longrightarrow \infty
\]
even without bounded gains. Indeed, along any bounded-ratio subsequence the outer shell supplies at least \(2+n_h\) terms each bounded below by \(1/(2+n_h)\) for a sufficiently small fixed exponent. Conversely, for bounded gains `ratio_suffices` uses the explicit cubic count `count_le` and a bound of \(16/(2+n_h)\) on the entire sum. `criterion_iff_margin` converts the ratio to the equivalent condition
\[
 \boxed{\ \tfrac12\log(1/h)-n_h-\tfrac12\log\log(2+n_h)
              \longrightarrow +\infty\ } .
\]
`sharp` gives this exact boundary for tracking. Vanishing normalized error is a stronger requirement than remaining in a single fixed identity region.

`canonical_iff` and `vacuum_sharp` specialize to an atlas point satisfying the actual `LatticeExact.Vacuum` constraint. They use `Packet.Chart.balanced_iff` and the exact raw decoding of the canonical amplitude. The additional `Decay` hypothesis says the two normalized coordinate sequences tend to zero off finite sets. Boundedness of atlas coordinates alone does not imply it.

These are one-time laws. The obstruction applies uniformly to normalized time-evolved states. The positive result is a preparation theorem. It proves neither a quantitative positive-time propagation rate nor a first-exit law for continuous monitoring.

## Verification

The 31 `TorusShell*.lean` modules were checked incrementally in dependency order with `lean -j2 --trust=0 -DwarningAsError=true`, using the project's Lean 4.24.0 environment and cached imports. All 52 `#print axioms` reports contain only `propext`, `Classical.choice` and `Quot.sound`. No new external imports or shared cache writes were needed.
