# Shear dynamics and measurement errors

These proof details accompany [the calibration result](TorusSharp.md). Notation is local to each section.

## Exact weak forces on the physical shear core

Import `TorusSharpForce` and open `ADM.Quantum.Sharp.Free`. Let \(A\) and \(B\) be bounded measurable translation-invariant real detector symbols on all complex labels. The hypothesis `SlotDeriv i a A B` asks only for
\[
 B(z)=\left.\frac{d}{dt}\right|_{t=0} A(z+t\,a\,e_i)
\]
at every \(z\), for the selected homogeneous slot and real \(t\). No derivatives in spectator modes enter. `slot_invariant` gives the derivative's translation invariance automatically because this slot has zero translation charge. `SlotDeriv.unique` and `SlotDeriv.unique_act` give uniqueness of the symbol and operator independently of the bound stored in a detector.

Write \(T_A\) for `A.act`. On the finite neutral core, with \(Q=(a_i+a_i^\dagger)/2\) and \(P=-ih(a_i-a_i^\dagger)\), `weak_Q` and `weak_P` prove
\[
 [T_A,Q]_{\rm weak}=-\tfrac i2 T_{\partial_{\mathrm{Im}\,z_i}A},
 \qquad [T_A,P]_{\rm weak}=ih T_{\partial_{\mathrm{Re}\,z_i}A}.
\]
Here the weak bracket means \(\langle jx,T_A j(Qy)\rangle-\langle j(Qx),T_A jy\rangle\) and likewise for \(P\). Thus for \(h\ne0\) the Heisenberg rates \(i[T_A,\cdot]/h\) are respectively \(T_{\partial_{\mathrm{Im}\,z_i}A}/(2h)\) and \(-T_{\partial_{\mathrm{Re}\,z_i}A}\). These partials are in raw label units. A rescaling of the quadratures also rescales their rates.

`gaussian_slot` uses `Shell.resample` and Fubini to integrate by parts in just one complex coordinate of the full Gaussian product. `slot_raise` and `slot_lower` give the exact ladder factors of the normalized monomials. `SlotDeriv.matrix` combines them, and `SlotDeriv.weak` extends the result by sesquilinearity. No cutoff limit enters, and arbitrary balanced wave occupations are included.

For a time-dependent Hamiltonian, the stated equalities apply separately at each time for which the two derivative detectors exist. The bounds and time dependence of those detectors, and passage from the weak identities to preservation of a closed operator domain by the propagator, are separate steps. No action of \(Q\) or \(P\) on \(T_A jy\) is assumed.

## Shear forces for the clipped nonlinear Hamiltonian

`Sharp.Free.clock_force` constructs a time-continuous physical detector for each real directional derivative of the full Hamiltonian symbol in a complex shear label. It works with every frame β, shear width ρ, clipping window w and real dilation m, including zero. The Hamiltonian is the actual `Osgood.clockK`, with multiplier −4/c, the project's clamped scale time, and all wave slots present.

The proof moves β.unit and m into the raw labels, applies the exact shear derivative of the clipping map, then composes with the derivative of the weak Hamiltonian on the compact weakened chart. Changing time moves only the first coordinate of that chart. Uniform continuity of the derivative there gives continuity in the supremum norm over all labels. Since the shear has zero translation charge, differentiation preserves all three residual symmetries.

For a fixed ρ and w one constant C works for **every** frame, time, shear i, label z and complex direction v. Writing B for the resulting force, the checked estimates are

\[
 |B_t(z)|,\ \|B_t.\mathrm{act}\|\;\le C\,|\beta.\mathrm{unit}\;m|\,\|v\|.
\]

Here β.unit² = ℏ. `clock_force_uniform` supplies the detector with this cap. `clock_force_operator` applies to any physical detector representing that same derivative. The operator bound follows from anti-Wick quantization on the full neutral space.

The estimate concerns a shear derivative of a clipped, already reduced generator. It does not establish a domain preservation or Heisenberg equation on its own.

## Closed graphs for the shear forces

Import `TorusSharpGraph` and open `ADM.Quantum.Sharp.Free`. For a linear core operator \(L\), `graph L` is the closure of \(\{(jz,jLz):z\in D\}\) in the product Hilbert norm. `graph_mem` and `graph_closed` give the core inclusion and closedness. Core symmetry extends to the graph by continuity (`graph_weak` and `graph_symmetric`), and density of \(j(D)\) makes the second coordinate unique (`graph_unique`).

With `Maximal L` the graph equals the weak adjoint relation (`graph_iff`). If bounded operators \(A,B\) satisfy
\[
 \langle jx,A jLy\rangle-\langle jLx,A jy\rangle
   = b \langle jx,B jy\rangle
 \qquad(x,y\in D),
\]
then `graph_linear` sends every graph pair \((v,w)\) to \((Av,Aw-bBv)\) in the same graph. The proof extends the identity in the second argument by continuity in the two graph coordinates, then uses maximality. It never requires \(A\) to preserve the algebraic core.

`graph_act` and `graph_scaled` specialize to detector operators and any complex generator factor \(\alpha\), giving the lower-left coefficient \(-\alpha b\). `graph_Q` uses \(b=-i/2\) for the imaginary derivative and `graph_P` uses \(b=ih\) for the real derivative. For \(\alpha=-i/h\) these coefficients are \(1/(2h)\) and \(-1\). The two specializations take maximality explicitly. This is an instantaneous generator identity. Time evolution also needs appropriate continuous operator paths.

## Closed pair propagation

Import `TorusSharpFlow` and open `ADM.Quantum.Sharp`. For an abstract complex Hilbert space use
`attribute [local instance] ADM.Quantum.TorusUnitary.Path.realE` as in the unitary modules.

```lean
obtain ⟨Y, hYs, hY⟩ := propagate_pair_bound G hG A κ s B hB hinv hxy
obtain ⟨hmem, hderiv, hbound⟩ := hY t
-- hbound C hC uses hC : ∀ r ∈ Set.uIcc s t, ‖B r‖ ≤ C
```

Here `hG` is closedness of the complex submodule, `hB` is operator-norm continuity,
`hxy` asserts initial membership, and `hinv` asserts that the block generator
`(v,w) ↦ (A.generator κ t v, A.generator κ t w + B t v)` preserves the submodule at each time.
`propagate_pair` takes the same arguments and omits the bound.

The witness `pairSecond A κ s B x y` integrates the transported forcing in the frame at
time `s`. Unitarity gives `‖Y t - A.U κ s t y‖ ≤ |t - s| * C * ‖x‖` in either time direction.
The pair projects to a solution through zero in the quotient by the underlying real
subspace. Grönwall uniqueness on an open interval containing both times forces it to
vanish there. The concrete domain and its invariance are inputs.

## Transporting a centered sharp observable

Let U(s,t) be the exact propagator of a `TorusUnitary.Path` with coupling κ and generator G. Set X(t) = U(s,t)x and suppose Y′(r) = G(r)Y(r) + Z(r). The results in `ADM.Quantum.Sharp` require no operator domain assumption beyond this vector equation.

* `ehrenfest` gives d⟨X,Y⟩/dt = ⟨X,Z⟩ by skew adjointness of G.
* `forced_pull` gives d[U(r,t)Y(r)]/dr = U(r,t)Z(r) for fixed t.
* For continuous Z, `forced_duhamel` and `ehrenfest_integral` give the two corresponding oriented integral identities on any finite interval.

For a real comparison f differentiable at every point between s and t, write R(r) = Y(r) − f(r)X(r). If ‖Z(r) − f′(r)X(r)‖ ≤ b on this closed segment, then

\[
 \|R(t)-U(s,t)R(s)\|\le |t-s|b,\qquad
 \|R(t)\|\le\|R(s)\|+|t-s|b.
\]

`center_difference` and `center_bound` follow by applying the mean value inequality to U(r,t)R(r). They need no continuity of Z or f′ and no normalization of x. They control vector errors directly, including components orthogonal to the evolved state. Identifying Y with the action of a particular sharp observable requires its separate domain propagation theorem.

## Classical values of the two shear forces

`TorusSharpVelocity` works in `ADM.Quantum.Sharp.Free`. Let R(v) be the exact directional derivative `Clock.response` of the clipped generator in the chosen complex shear label, using unit quantum amplitude before the √ℏ dilation. The two translation-invariant detector symbols are

\[
 V_Q=\frac{\sqrt2}{2\rho}R(i),\qquad
 V_P=-\frac{\sqrt2\rho}{2}R(1).
\]

Both are bounded and continuous in the labels. They are continuous in clock time in the uniform norm over all labels. For a moving segment γ and every |t| ≤ T, the inner-quarter assumption gives a neighborhood of each shear line on which clipping is inactive. Differentiation there recovers the two Hamiltonian derivatives with their correct signs and reciprocal units. The segment's Hamilton equations identify these values at its canonical label with the actual derivatives of the stored shear and its conjugate momentum. No homogeneous-wave restriction enters this proof.

`moving_reading` extends the fixed-detector component of `Osgood.Propagates` to time-dependent detectors. A uniform symbol perturbation ≤ r changes the residual on a normalized state by at most 2r, also after dilation. Compactness of the time interval then gives one ℏ threshold for the entire detector family.

Under `Moving.Segment` and `Propagates`, `velocities` gives one threshold for all five pairs. On the same evolved packet each √ℏ-dilated velocity detector acts like the corresponding classical derivative, with an error tending to zero in Hilbert norm uniformly over the observation interval. This assertion concerns the selected packet family. It does not require strong convergence on all Hilbert vectors, an operator-norm classical limit, or a joint sharp measurement of noncommuting observables.

## Sharp shear at the launch of a projected packet

Import `TorusSharpLaunch`. The declarations are in `ADM.Quantum.Sharp.Free`.
For a moving segment, let `hi` be the `Initialized (Motion.label β ρ γ 0) ψ` witness returned by `Motion.Moving.Segment.prepared`. Then `chart_initialized hi i` applies directly for each `i : Fin 5`. It gives representatives `q h` and `p h` in the closure graphs of `Q i` and `P h i` on the same normalized `ψ h` at every positive `h`. With \(s=\sqrt{2h}/\rho\), it proves
\[
 \|s q_h-q_{0,i}\psi_h\|\to0,\qquad
 \|s^{-1}p_h-p_{0,i}\psi_h\|\to0
\]
as \(h\downarrow0\). The centers are the actual chart coordinates of \(\gamma(0)\).

### Exact noise and neutral projection

`EigenSlot.launch` starts from the occupation recurrence for a single shear annihilation eigenvalue \(z\) on a unit neutral vector \(x\). Summability of the created vector \(y\) follows from the recurrence and its norm squared is \(1+|z|^2\). Then \(v=y-\bar z x\) is unit and orthogonal to \(x\). Testing all finite occupations and using maximality gives the two closed graph values
\[
 Q_i x=(\operatorname{Re}z)x+\tfrac12 v,\qquad
 P_{h,i}x=2h(\operatorname{Im}z)x+ihv.
\]
`projected_eigen` proves the recurrence survives projection since adding one homogeneous particle leaves the translation charge unchanged. `finite_eigen` also treats occupations outside the embedded finite set. `fixed_eigen` applies to square-summable labels with arbitrary spectator support.

For an admissible finite packet (`finite_rms`) or a fixed square-summable label (`fixed_rms`, `chart_rms`), the physical errors centered on that packet's own label are exactly
\[
 \Delta(sQ)=s/2=\frac{\sqrt h}{\sqrt 2\rho},\qquad
 \Delta(s^{-1}P)=h/s=\frac{\rho\sqrt h}{\sqrt2}.
\]
Their product is \(h/2\).

### Rounding and limits

`Initialized` allows finite approximating labels to vary with \(h\). The eigenvalue belongs to the actual approximant. `EigenSlot.husimi_variance` proves the unscaled centered Husimi second moment is exactly one. For \(c\) the target shear label and \(Y_i\) the unscaled Husimi coordinate,
\[
 \min(|\sqrt h z_h-c|^2,1)
 \le 2\,\mathbb E\min(|\sqrt h Y_i-c|^2,1)+2h.
\]
The test on the right is bounded, continuous and translation invariant. Localization therefore identifies the limiting center (`eigen_label_tendsto`), giving `sharp_launch` and `initialized_launch`. This proves strong centering at the target without requiring a rate for rounding. The exact square-root rate above refers to the packet's own center. These statements concern the initial slice. They do not assert domain propagation or unbounded moment convergence for arbitrary localized states.

## Single-shear occupation criterion

Import `TorusSharpNumber` in `ADM.Quantum.Sharp.Free`. For \(h>0\) and any neutral Fock vector \(x\), `count_iff_graph hh` proves
\[
 \sum_\mu n_i(\mu)|x_\mu|^2<\infty
 \quad\Longleftrightarrow\quad
 x\in\operatorname{Dom}\overline{Q_i}\cap\operatorname{Dom}\overline{P_{h,i}} .
\]
The statement uses `Summable (countWeight i x)`. This is the quadratic form domain of the number operator at one homogeneous shear. It requires no bound on total occupation, other modes, or a second number moment.

`graph_of_count hh hc` constructs both ladder vectors by reindexing the all-occupation sum. A homogeneous particle carries zero translation charge, so the new vectors remain neutral. The same finite occupation truncations then converge in both graph norms. Conversely, `count_hasSum` uses the creation vector obtained from the two graph values \(q,p\) to compute the sum as \(\|\mathrm{creator}(h,q,p)\|^2-\|x\|^2\). This proves `count_of_graph hh hq hp` without assuming any convergence of the number sum.

For \(\|x\|=1\), `husimi_count hh hx hc` gives integrability and the measured second moment about the origin,
\[
 \int h|z_i|^2\,|\mathrm{analyze}(x)(z)|^2\,d\mathrm{law}(z)
 = h\left(1+\sum_\mu n_i(\mu)|x_\mu|^2\right).
\]
The extra unit is the correction from creation. The theorem assumes summability before evaluating the real-valued infinite sum and integral.

## Reading the five shear pairs with one phase-space sample

Fix the width \(\rho>0\) and Planck parameter \(h>0\). For a unit physical
state \(x\), the existing Husimi law uses density \(|\operatorname{analyze} x|^2\)
with respect to the reference Gaussian product. Its mass is one by
`Packet.husimi_mass`. The physical sample is \(w=\sqrt h\,z\).
A shear slot is neutral under the residual translations. Its decoded values are
\(\sqrt2\,\mathrm{Re}\,w_i/\rho\) and
\(\sqrt2\,\rho\,\mathrm{Im}\,w_i\).

Suppose the scaled closed position and momentum graphs both contain the
state, with respective outputs \(y_q,y_p\). For any target pair \((q,p)\), set
\(\alpha=(\rho q+i p/\rho)/\sqrt2\). Then `husimi_exact` proves integrability and
\[
 \mathbb E_x |w_i-\alpha|^2
 = \tfrac{\rho^2}2\|y_q-qx\|^2+
   \tfrac1{2\rho^2}\|y_p-px\|^2+\tfrac h2 .
\]
The graph equations give the coefficient of the creation vector at every
occupation. Its transform multiplies the wave by \(\overline{z_i}\) almost
everywhere. The norm identity follows by isometry and the weak canonical
relation. No operator product domain, state factorization, or global particle
number bound is assumed. `husimi_floor` proves a total lower bound of \(h\),
with equality exactly when the centered annihilation vector vanishes. The
added measurement term \(h/2\) is distinct from the total minimum.

For `SharpTracks` and unit states, `SharpTracks.husimi` proves uniform
convergence of each second moment to zero on the prescribed two-sided time
interval as \(h\downarrow0\). `SharpTracks.husimi_joint` adds all five on
the same sample. `Husimi.loss_coordinates` identifies this sum with the
weighted squared error of all ten decoded real coordinates.
`moving_husimi_tail` gives uniform vanishing of the probability of exceeding
any fixed positive error radius along the actual interacting
`packetState` under `Segment`, `Corresponds` and `Initialized`. The comparison
target depends on time. The sample coordinates and their decoding do not.
This is a one-time joint law on the existing physical sector. It requires no
independence of slots and gives neither a simultaneous sharp spectral measure
nor a claim about disturbance under repeated sampling.

## Divergent sharp shear errors at fixed classical localization

Import `TorusSharpEscape` in `ADM.Quantum.Sharp.Free`. Write
\(r=\sqrt{2h}/\rho\), the physical scale `positionScale ρ h`.
For any neutral `Packet.Localized` family \(\psi_h\), positive tolerance
\(\varepsilon(h)\to0\) and prescribed function \(R(h)\), `escape_controlled`
constructs a second family \(u_h=j z_h\) at the same label. For every \(h>0\),
\(u_h\) has norm one and finite occupation support,
\(\|u_h-\psi_h\|\le\varepsilon(h)\), and for every slot \(i\) and
all complex centers \(a,b\),

\[
 \|r\,j(Q_i z_h)-a u_h\|>R(h),\qquad
 \|r^{-1}j(P_{h,i}z_h)-b u_h\|>R(h).
\]

This includes centering by the states' own expectations. All ten graph
values exist by `graph_mem`. `escape_wave` takes \(\varepsilon(h)=h\).
`escape_diverges` also takes \(R(h)=1/h\), proving divergence for arbitrary
moving centers. No regularity of the chosen family in \(h\) is asserted.

### How the probability and the cost separate

Truncate the input on a finite set of neutral occupations to error below
\(d^2/2\), with \(d=\min(\varepsilon/4,1/4)\). Add amplitude \(d\) on one
pure homogeneous number state with all five occupations equal to \(n\).
Choose \(n\) so the state misses the old support and its five upward neighbors
also miss the supports of all ten images. The unnormalized norm lies
in \([1,2]\). In the upward neighbor the two errors have amplitudes of
modulus \(rd\sqrt{n+1}/2\) and \(hd\sqrt{n+1}/r\) before normalization,
independent of either center. The old component cannot cancel them.

Normalization can only decrease each wave-bearing probability relative
to the original state. `WaveLe.cap` preserves hard linear-frequency bounds.
`WaveLe.mean_weighted` preserves every nonnegative weighted mean bound
that assigns zero weight to shears. `escape_optimal` realizes the sharp
minimum linear-frequency cap for any label of finite first frequency
moment. `escape_vacuum` has only pure shear support and zero wave cost
while converging in norm to the vacuum. A cap on total particle number
is a different condition and is not preserved.

### Einstein data and scope

`escape_atlas` pairs each constrained chart point with an `Initialized`
reference and a nearby escaping family. `escape_tail` uses the explicit
vacuum datum with every standing mode and all five shears active.
`chart_escape` states divergence about the given chart coordinates.
`Escapes.not_initialized` rules out the stronger projected coherent
preparation condition for the perturbed family, consistently with
`initialized_launch`. The construction concerns initial states.
The propagation argument is in [the calibration result](TorusSharp.md).

## A finite number of copies cannot certify small shear fluctuations uniformly

`TorusSharpTest.lean` works in `ADM.Quantum.Sharp.Free`. Fix a localized
input family, a frame, a width and a clipped clock. For each \(h>0\)
prescribe a finite sample budget \(m(h)\), an accuracy \(\delta(h)>0\)
and an arbitrary lower bound \(R(h)\) on sharp errors. The budget and
accuracy may vary without any regularity assumption.

`escape_test_at` produces one competing family **after these choices and
before the tests**. It is localized at the same center and preserves the
wave-support and wave-cost comparison `WaveLe` at launch. For \(|t|\le T\)
every one of its ten scaled shear graph values is farther than \(R(h)\)
from every complex scalar multiple of its state. This includes centering
on its own expectation. The two families satisfy `Test.Hidden` at every
positive \(h\), with no time restriction on the comparison measurements.

* `single` bounds the difference of expectations of every contraction
  on the actual neutral space by \(\delta(h)\).
* `joint` gives the same bound for any \(n\le m(h)\) independent
  preparations. The observation times can differ. The two unit vectors
  representing the joint preparations must have overlap modulus equal
  to the product of the single-copy overlap moduli. The proof thus
  covers product states with arbitrary common isometric processing.
  `Test.Hidden.repeated` takes the usual complex overlap power directly.
* `Test.Bound.event` bounds each event probability difference by
  \(\delta(h)/2\). `Test.Bound.variation` bounds the complete outcome
  laws of any finite POVM by that amount in total variation.
  `Test.Bound.success` gives equal-prior discrimination success at most
  \(1/2+\delta(h)/4\). `escape_test` takes \(\delta(h)=h\).

`escape_test_contrast` specializes to an initialized family under
`Segment` and `Corresponds`. Both families then obey `Propagates` for
the same orbit and detector. The initialized one has `SharpTracks`,
whereas the competitor has it for no trajectory. In particular, the
second family does not satisfy the stronger initialization hypothesis.

### Estimate

`TorusSharpTestPure.lean` proves the following for any contraction \(A\)
and unit vectors \(X,Y\). Subtract the projections of \(X\) and \(Y\)
onto the other vector in the two terms of the expectation difference.
The cross terms cancel and each residual has length
\(\sqrt{1-|\langle X,Y\rangle|^2}\). Hence
\[
 |\langle X,AX\rangle-\langle Y,AY\rangle|
 \le 2\sqrt{1-|\langle X,Y\rangle|^2}
 \le 2\sqrt{n}\,d
\]
when the overlaps multiply in modulus and each input pair differs by
at most \(d\) in norm. The second inequality sums the individual
squared-overlap deficits. For an event effect \(B\) the contraction
\(2B-I\) supplies the factor of two improvement in probability.
The call to `escape_flow_at` uses
\(d=\min(\delta(h),h)/(2\sqrt{m(h)+1})\), which always tends to zero.

The competitor can depend on the prescribed budget. This bound does
not give a single pair of fixed distinct states that defeat every
sample size. It concerns measurements on supplied independent copies.
It makes no assertion about access to their source or extra interactions
with the preparation device.
