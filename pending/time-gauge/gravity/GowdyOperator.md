# The spatial mean of the polarized Gowdy metric in the physical Hilbert space

The entry point is [GowdyOperator.lean](GowdyOperator.lean) in
`ADM.Gowdy.Operator`. The construction uses the translation-fixed paired
product space `ADM.Gowdy.Physical.fixed` and its unit vacuum. The area
$s$ at preparation and both endpoints $a,t$ are positive. The result is
for the nonzero frequencies of polarized vacuum Gowdy on the three-torus.

**An accumulated change and an instantaneous rate have different domains.**
The accumulated change of the spatial mean of $\gamma$ has a densely
defined closed symmetric realization on the physical Hilbert space.
It includes the vacuum and a common dense linear space of projected
coherent excitations. Every matrix element on this space is differentiable
in the final area. For every nonzero input in the space, no physical
Hilbert vector represents the resulting instantaneous derivative against
all the test states. `physical_observable` and `instantaneous_obstruction`
collect these results.

## What is being quantized

The circle has circumference $T=2\pi$. In the orthonormal real spatial
frame of `Back.Cutoff` the cosine and sine functions each have amplitude
$1/\sqrt{\pi}$. For $k=n+1$ there are two independent real oscillators.
Each has canonical momentum $p=tq'$ and energy
\[
 H_k(t)=\frac{p^2}{2t}+\frac{t k^2 q^2}{2}.
\]
The finite reconstruction gives $\partial_t\bar\gamma=T^{-1}\sum H_k$.
In particular the division by $T$ is required for a **spatial mean**.
`frame_mean_derivative` and `frame_mean_interval` in
[GowdyOperatorFrame.lean](GowdyOperatorFrame.lean) derive this factor from
`Back.Frame`. They hold after every real linear functional on an arbitrary
real algebra. The homogeneous initial position and momentum are set to
zero in this comparison.

Use the scaled initial coordinates $Q=\sqrt{k}\,y(s)$ and
$P=y'(s)/\sqrt{k}$ with $y=\sqrt t\,q$. The columns of the exact Gowdy
transfer give the position and momentum at area one as linear combinations
of $Q,P$. `normalized_launch` recovers the specified initial quadratures.
`ordered_energy` proves, in a possibly noncommutative real algebra, that
the resulting energy is exactly
\[
 A Q^2+B(QP+PQ)+C P^2 .
\]
Here $(A,B,C)$ are the three coefficients of `Renorm.raw k s t`.
This proves the ordering and the finite-frame comparison without using
commutation assumptions to rearrange any products. The separate choice
of vacuum is the normalized scaled Schrödinger vacuum at $s$.

## Canonical domain and physical restriction

[GowdyOperatorDomain.lean](GowdyOperatorDomain.lean) uses finite linear
combinations of displaced Gaussians multiplied by polynomials. Their
readings are elements of Lebesgue $L^2(\mathbb R)$. Equality in $L^2$
implies pointwise equality of the continuous representatives, hence
equality of their derivatives. The dense subspace `packets` is invariant
under $Qf(x)=x f(x)$ and $Pf(x)=-i f'(x)$. Integration by parts proves
symmetry. `canonical_commutator` in
[GowdyOperatorCCR.lean](GowdyOperatorCCR.lean) proves $QP-PQ=iI$ for the
two complex-linear endomorphisms of this common subspace. `ordered_read`
and `site_ordered` connect those operators to the actual paired action.

For a real quadratic form set $\mu=(A+C)/2$ and $z=(A-C)/2+iB$.
The one-oscillator vacuum term is $\mu\Omega$ and the remaining vector
is $z(2x^2-1)\Omega(x)$. That polynomial Gaussian is orthogonal to the
vacuum and has squared norm two. For the two real oscillators in one
frequency the corresponding unit vector is
\[
 e=\frac12\big[(2x^2-1)+(2y^2-1)\big]\Omega_2(x,y).
\]
It is rotation invariant. The paired vacuum output after subtracting
$c$ per real harmonic is $2(\mu-c)\Omega_2+2z e$. The proofs use actual
Gaussian ladder identities and the coherent-state Gram kernel.
`siteEnergy_rot` checks covariance at every angle, including on displaced
states. Inserting $e$ at one site gives the orthonormal physical family
`physicalPair`.

The ambient coherent products differ from the reference in finitely
many sites. `gen_induction` proves totality. For any prescription with
$\sum_k|\mu_k-c_k|<\infty$ and $\sum_k|z_k|^2<\infty$, the infinitely
many untouched sites give an absolutely summable scalar part and an
orthogonal norm-convergent vector part. The finitely many displaced
sites require only their ordinary local action.

[GowdyOperatorGraph.lean](GowdyOperatorGraph.lean) closes the linear span
of the resulting input-output pairs. Symmetry and totality imply that
the closed relation is the graph of a single-valued linear map. The graph
is invariant under independent site rotations. Averaging both components
over the residual translations $\theta_k=k\delta$ preserves the graph
and gives a dense physical domain. The average used for this span is
unnormalized. Its action on a fixed vector is multiplication by $T$.

The common space `test` is the linear span of those averaged coherent
products. `Prescription.restricted_closure` proves that the restriction
to `test` has precisely the stated closed physical realization as its
graph closure before dividing by $T$. `Prescription.metricMean` scales
the operator by $T^{-1}$ and `Prescription.metric_closed` proves its
graph closed. Symmetry, density and closability are proved here. The [spectral analysis](GowdySpectrum.md)
proves essential self-adjointness and constructs the measurement law.

## Accumulated operator

Use the prescription in [GowdyRenorm.md](GowdyRenorm.md). The scalar
subtraction per real harmonic is
\[
 c_k(t)=\frac{k}{2}+\frac{1}{16kt^2},\qquad
 \int_a^t c_k(u)\,du=\frac{k(t-a)}2+\frac{1/a-1/t}{16k}.
\]
The construction fixes this finite part. Adding an independent finite
scalar changes the expectation convention. The oscillator sum comes
before the division by $T$ in the definitions `motion`, `changeVector`,
`truncate` and `rate`. The corresponding metric quantities are
`gammaChange`, `gammaVacuum`, `truncRate` and `gammaRate`.

For $m=\texttt{meanChange}(s,a,t)$ per real harmonic and
$z_k[a,t]=\int_a^t z_k(u)\,du$, the actual physical vacuum output is
\[
 \Delta\bar\gamma_{s;a,t}\,\Omega
 =\frac{2}{T}\left(m\Omega+\sum_{k\ge1}z_k[a,t]\,e_k\right),\qquad
 \operatorname{Var}_{\Omega}(\Delta\bar\gamma_{s;a,t})
 =\frac{4}{T^2}\sum_{k\ge1}|z_k[a,t]|^2.
\]
`pairEmbedding` is an isometry from counting-measure complex $L^2$ into
the physical subspace. `gamma_vacuum` and `gamma_variance` connect the
formula to the closed operator. `truncChange_limit` establishes norm
convergence on the entire common core, including displaced states.
`gamma_add` proves additivity for arbitrary positive intermediate areas.
`gamma_joint` proves strong continuity in both endpoints on this core.
The vacuum output vanishes on a zero-length interval and is nonzero for
sufficiently close distinct endpoints. `nearby_nonzero` gives the
corresponding result for each unit test input.

For $a\ne t$ the accumulated operator is unbounded even on this core.
[GowdyOperatorGrowth.lean](GowdyOperatorGrowth.lean) projects a coherent
displacement of unit size in the cosine coordinate at a single frequency.
The inputs have norms at most $T$. The component of the output along the
unit radial pair at that frequency is
\[
 e^{-1/4}\left(\frac{t-a}{2}k+\frac{m}{2}\right)+o(1).
\]
The proof uses the exact quadratic action, the integrated subtraction and
decay of the pair coefficients. `metric_unbounded` applies to the closed
realization and `no_bounded_extension` already follows from testing on
the projected coherent core.

## What fails at a single area

On `test` the instantaneous rate exists as a Hermitian sesquilinear form.
`rate_series_test` and `truncRate_limit` prove convergence of its matrix
elements. `gamma_deriv` identifies them with the derivative of the
accumulated matrix elements. `rate_independent` removes the lower endpoint.
The proof separates the differentiable scalar tail from finitely many
nonvacuum matrix corrections.

The obstruction concerns an operator-valued derivative. At an untouched
site, swapping the local vacuum and its radial pair excitation produces
orthogonal probes at distinct high frequencies. `corrected_slope_diverges`
and `truncRate_diverges` give divergent difference-quotient norms and
divergent instantaneous cutoff norms on every unit test input. The
subtractions can depend arbitrarily on area or cutoff and may be complex.
They change only the component along the input.

The swapped vectors need not lie in `test`. To rule out even a vector
representing the derivative against just the common core, the proof uses
a coherent displacement with its vacuum overlap removed. Its two-quanta
overlap is nonzero by `center_signal`. The translation average of such a
probe at a vacant high-frequency site belongs to `test`. For each
nonzero input choose a coherent product with nonzero overlap. The
corresponding unaveraged probes are orthonormal in the ambient space,
and averaging against a fixed output multiplies inner products by $T$.
The coefficients required of a representing vector would be a fixed
nonzero multiple of the nonsquare-summable instantaneous pair amplitudes,
contradicting Bessel's inequality. `no_test_derivative` includes arbitrary
scalar adjustments. `gamma_representable_iff` shows that the only input
in this common space admitting a representing vector is zero.

## A state-independent high-frequency coefficient

For a unit test state $x$, let $D_N$ denote the normalized instantaneous
sharp cutoff through the first $N$ positive frequencies. Then
\[
 \lim_{N\to\infty}\frac1N
 \left\|(D_N-\langle x,D_Nx\rangle I)x\right\|^2
 =\frac{1}{16\pi^2t^2}.
\]
In fact `gamma_offset` proves that beyond a finite threshold the
difference from the vacuum variance is exactly constant. Each new
frequency contributes $4|z_k|^2/T^2$, and
$|z_k|^2\to 1/(16t^2)$. The threshold can depend on the state.
`gamma_universal` and `area_identified` allow different preparation areas
and different normalized test states. Equal eventual variance sequences
force equal positive areas. This is an identification using quantum
second moments of specified cutoff observables. It supplies no estimator
from a single draw and no claim about every vector in the completed space.

The results concern the spatial mean of a reduced metric variable. They
exclude the homogeneous oscillator, area zero, pointwise exponentials of
the metric, and unrestricted gravity. No conclusion about the existence
of time outside this reduced model follows from these operator identities.
