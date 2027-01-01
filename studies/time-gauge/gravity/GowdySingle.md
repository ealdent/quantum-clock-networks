# One physical system, one readout of both Gowdy areas

The result is for the existing reduced polarized vacuum model and its
paired unitary on the residual translation-fixed Hilbert space.  The
input and measurement can be calibrated from a parameter set \(K\) of
ordered positive area pairs. Neither depends on which \((s,t)\in K\)
actually occurs.

## Exact statement

The main results are `ADM.Gowdy.Single.single_observation` for both
endpoints and `ADM.Gowdy.Single.universal` for arbitrary reports.
`finite_iff`, `single_iff` and `readable_iff` give the following three
equivalent properties of **any** \(K\).

* Its closure in the positive quadrant is compact and contains at most
  one point of the diagonal \(s=t\).
* A single physical input and a finite continuous detector can estimate
  both log areas to arbitrary uniform accuracy and confidence. The
  detector and preparation may be chosen afresh for each requested
  precision and confidence in this weaker formulation.
* A single fixed finite set of harmonic indices \(S\) and a family of
  finite physical POVMs indexed by a known launch amplitude \(r\ge 1\)
  suffice. For every \(\delta>0\) there is \(C_\delta>0\) such that
  \[
    \sup_{(s,t)\in K}
    {\Pr}\{\|\widehat L-(\log s,\log t)\|_\infty\ge\delta\}
    \le C_\delta/\sqrt r.
  \]
  The prepared vector, POVM and decision table at a given \(r\) are
  already fixed across all requested errors and confidences.

The upper bound holds both for the exact normalized ring product
`prepared S r` and for an explicitly truncated, normalized finite
superposition `finiteInput S r`. Each is propagated once by
`Physical.evolve s t`. There is no tensor power of copies of the
input. The outcome alphabet of the instrument grows with \(r\), as does
its implementation depth. The theorem fixes the number of excited
harmonics and the number of supplied states. It permits unbounded launch
amplitude and detector resources. It does not identify an uncalibrated
external time or prove a clock in unrestricted 3+1 gravity.

## Complete information including the diagonal

On **every compact** \(K\), including a full positive rectangle, the
single preparation and reader in `universal` recover signed elapsed area
\(t-s\) at the same rate. They also recover both log areas on every
subset \(|t-s|\ge\eta>0\). The construction is independent of \(\eta\).
Thus it recovers both endpoints pointwise for every unequal pair, and
uniformly at each positive distance from the diagonal.

For an arbitrary metric target space \(Y\) and report \(f:K\to Y\)
represented by a function on pairs, this same procedure followed by
applying \(f\) to the decoded pair works uniformly **if and only if**
\(f\) is continuous on \(K\) and constant on the equal-area pairs in
\(K\). In Lean, `Identifiable` states this condition. `Reports` gives
the rate for the fixed preparation and device. `Learns` permits any
finite continuous detector law and any output table for each requested
accuracy and confidence. The three are equivalent.

To see necessity, use a detector with failure below \(1/3\) at radius
\(\delta\). Fix \(z\in K\). The probability of a record outside the
\(\delta\)-ball around \(f(z)\) remains below \(2/3\) near \(z\).
Therefore the ball around the nearby target must overlap the ball
around \(f(z)\). This forces continuity. Equal-area evolutions are
identical for every input. For full endpoint estimation, even two
different equal-area points in the closure are fatal by
`Detector.closure_bound` and `Detector.diagonal_bound`. Finite output
at a single fixed tolerance and failure below one already forces a
finite cover of the log parameters by bounded balls. This explains
the compact-closure condition in the full endpoint theorem.

## Why a fixed finite set of frequencies suffices

Write \(k=i+1\) and \(M=M_k(s,t)=\begin{pmatrix}a&b\\c&d\end{pmatrix}\)
for the exact transfer on the scaled canonical oscillator. A momentum
launch produces the column \((b,d)\). Our three ideal readouts determine
\(b^2,d^2,(b+d)^2\), hence every squared linear combination. The inverse
transfer has first row \((d,-b)\), so `global_separate` obtains separation
of distinct endpoint pairs modulo the diagonal from `Endpoints.identify`
in reversed order.

Pointwise separation alone would generally give a number of frequencies
depending on the target resolution. A separate local argument removes
that dependence.

* In `Growth` through `Local` the differential of
  \(d_0 b-b_0 d\), at the base column \((b_0,d_0)\), is
  \(k(-ds+D_k\,dt)\), with
  \(D_k=d^2+(1+1/(4k^2t^2))b^2\). This energy strictly decreases from
  1 as the final endpoint increases through the initial one. Its
  derivative is \(-b^2/(2k^2t^3)\), which cannot vanish on any open
  interval by the transfer determinant. At high frequency \(D_k\to1\).
  Off the diagonal, two harmonics thus have independent differentials.
  Local orientation of the column removes the square ambiguity. Two
  applications of Rolle's theorem prove local injectivity.
* In `Near` through `Equal` the zero-delay degeneracy needs different
  analysis. On a small square around any diagonal point the lowest
  harmonic has \(a,d>0\). At fixed \(s\) the combination
  \(J=(1+1/(4k^2t^2))ab+cd\) starts from zero and has derivative
  \(-ab/(2k^2t^3)\) by polarization of the energy. Since \(b\) has the
  sign of \(t-s\), this gives \(J<0\) on both sides of the diagonal.
  Along a nonzero level of \(b\), increasing the initial endpoint
  increases the final endpoint and locally increases \(d\). This
  follows from the two exact column derivatives, evaluated at possibly
  different intermediate points. An intermediate value argument and a
  maximum on the closed rectangle between any two candidates promote
  local increase to strict ordering. Thus one harmonic suffices there,
  up to the unavoidable diagonal equivalence.
* At two *different* equal-area points take \(C\) strictly between the
  two values of \(1+1/(4k^2t^2)\). `Near.tilt_factor` proves that on
  each small box and off its diagonal,
  \[
    d^2+C b^2-1 = (C-1-1/(4k^2u^2))J_*
  \]
  for an intermediate area \(u\) in that box and \(J_*>0\). This is
  the mean value theorem with \(b\) factored by the signed delay. The
  signs in the two boxes are opposite. This proves separation even as
  both displacements approach zero.
* `fixed_sites` uses a finite subcover of the compact pair space. It
  works after identifying all diagonal pairs with each other.
  `fixed_sites_unique` recovers full separation under the sharper
  prior condition above.

## Physical readout and probability estimate

At each active paired oscillator take the normalized integral over
rotations of the coherent state with label \((0,r,0,0)\). Unselected
sites are paired vacua. Every factor is rotation invariant, so the
product is exactly physical. The squared norm of the unnormalized
integral is at least \(2\pi e^{-1}/r\), by the positive coherent overlap
on \(0\le\theta\le1/r\). When one site is tested, all other rings remain
normalized. The projection of each point of the test orbit is identical
because only that factor changes under the appropriate spatial shift.

For a setting \((i,a)\), \(a=(1,0),(0,1),(1,1)\), take the displacement
\(v=(-u a_1,u a_2,0,0)\) with \(u=c_*/r\) for a common \(c_*>0\).
With \(P\) the orthogonal projection onto the physical space, the
readout at that site is the compression of
\((W_2(v)+W_2(-v))/4\). Its norm is at most \(1/2\). Weyl covariance
under the actual unitary, the coherent displacement estimate, and the
single-site normalization bound yield
\[
 \|(B_{i,a}-\lambda_{i,a})\psi_{s,t}\|^2\le C_{i,a}(s,t)/r,\qquad
 \lambda_{i,a}=\frac1{4\pi}\int_0^{2\pi}
    \cos(c_*(a_1d+a_2b)\cos\theta)\,d\theta.
\]
Here \(C_{i,a}\) is continuous. On the calibrated compact set the
argument before multiplication by \(\cos\theta\) has absolute value
below \(\pi/2\). On that branch the response is positive and strictly
decreasing in the absolute value. All readout operators are specified
without the unknown transfer matrix.

For each setting let \(B\) be this symmetric compression and let
\(D=(I+B^2)^{-1}\). We use two symmetric operators \(2D-I\) and \(2BD\).
Their squared norms on any vector sum to the squared norm of the
vector. The elementary alphabet records a setting and one bit, with
each map divided by the square root of the number of settings. For the
ideal scalar model the maps are replaced by their values at
\(B=\lambda\). The squared amplitude of the true bit determines
\(\lambda\) on \(0<\lambda\le 1/2\).

A record of length \(n\) has Kraus map \(K_\omega\) given by the
ordered product of those elementary maps. `Instrument.effect_sum` and
`Instrument.effect_born` prove that the finite family
\(K_\omega^\dagger K_\omega\) is a normalized POVM on the physical
space with exactly the asserted probabilities. In particular this is a
single readout, with no joint sharp measurement of position and momentum.

The compression formula does not require access to the infinite set of
unexcited sites. In `Twirl` through `Supported` we replace each local
displacement by its uniform rotation average on the full product space.
Its restriction gives the compression exactly. The entire instrument
extends from the physical subspace to this ambient space. Each branch and
its effect commute with every independent sine-cosine rotation and with
arbitrary unitaries on each spectator site. `Supported.effect_restrict`
and `Supported.probability` give equality of the restricted effects and
outcome laws.

Only the **scalar comparison law** is independent across letters.
If \(a_j\) denotes its elementary real amplitude, the discrepancy on an
input \(\psi\) is \(E=\sum_j\|K_j\psi-a_j\psi\|^2\). The operator
\(C=\sum_j a_j K_j\) is a symmetric contraction. The record overlap is
controlled by \(C^n\), and `linear_power` proves
\(I-C^n\le n(I-C)\) as forms. This gives the crucial bound
\[
  \sum_\omega\|K_\omega\psi-a_\omega\psi\|^2\le n E.
\]
Thus the quantum probability of any event is at most twice its scalar
comparison probability plus \(2nE\). The decoder minimizes the squared
distance of empirical frequencies from the ideal probability table on
the compact closure of \(K\), with a fixed choice at ties. Compact
separation and the elementary count variance bound give
\(C_\delta/n+D n/r\) for the actual failure probability.
Choosing \(n=\lfloor\sqrt r\rfloor\) proves the stated rate. The proof
also covers any closed set of true and decoded pairs disjoint from
observational equivalence on \(K\) (`Faithful` and `all_compact`).
This yields the result for every identifiable report. The proof uses
noncomputable choices of a finite subcover and of table minimizers.
It gives no numerically optimized frequency list or resource constant.

## Strict finite preparation

The Hilbert basis here is `Occupation.fixedBasis`, indexed by the
translation-balanced circular occupations of the entire tower.
`launch_support` proves that at every occupied site both circular
occupations coincide. All other sites are vacant. At each active
harmonic the exact marginal \(p_n\) of the pair \((n,n)\) satisfies
\[
 \sum_n p_n=1,\qquad (n+1)^2p_{n+1}=(r^2/4)^2p_n .
\]
This follows from the paired coherent coefficients and the normalized
circle integral. With \(N=2n\), `launch_second` and
`launch_concentration` give
\[
 {\mathbb E}N^2=r^4/4,\qquad
 {\mathbb E}\big(N/r^2-\tfrac12\big)^2\le r^{-2}.
\]
The proof uses the exact identity
\(\mathbb E[(n-d)^2(n+d)]=d^2\) with \(d=r^2/4\).

`finiteInput` projects onto the finite set with \(N_i\le r^2\) at
every active site, then normalizes. A nonzero vacuum coefficient makes
normalization legitimate even at the smallest radius. The resulting
state has squared distance at most \(16|S|/r^2\) from the ideal product.
The *same* POVM and table work by a direct comparison on each event.
On every occupation with nonzero coefficient the total free weighted
number is at most \(r^2\sum_{i\in S}(i+1)\), and `weight_budget` proves
the associated finite mean bound. This cutoff applies to the preparation.
The evolution and effects act on the full physical Hilbert space.

## What the launch costs in geometry

Here \(\Gamma\) is the existing renormalized accumulated change of the
spatial mean of the inhomogeneous metric variable \(\gamma\) in the
paired tower. The PVM is `Operator.Spectrum.measurement`. It includes
the chosen scalar subtraction and the contribution of the whole
unexcited tower. The homogeneous degree of freedom and instantaneous
rate are outside this statement.

Use a positive reference \(s\) and a positive ordered pair \(a,t\).
For the accumulated prescription \(A\), let
\[
  m(A,S)=\frac1{2\pi}\sum_{i\in S}(A.F_i)_{pp},\qquad
  C(A,S)=\left(\frac{\mathrm{fluctBound}(A,S)}{2\pi}\right)^2.
\]
The operator domain of the normalized ring product follows by
integrating the closed graph over the finite independent rotations
(`prepared_domain`). `gamma_graph` gives its actual action. Each active
site contributes \(r^2 (A.F_i)_{pp}\) times the vector up to a norm
error of order \(r^{3/2}\). The other sites contribute a bounded
vector, by absolute summability of the scalar residual and square
summability of the orthogonal two-quantum amplitudes. The factor
\(2\pi\) is the spatial period used for the mean.

For the ideal ring product, `geometric_moment` proves integrability and
\[
 \int (\Gamma/r^2-m)^2\,d\Pr \le C/r .
\]
For the finite superposition, `finite_geometric_tail` proves
\[
 \Pr\{|\Gamma/r^2-m|\ge\delta\}
 \le \frac{2C}{r\delta^2}+\frac{32|S|}{r^2}.
\]
The latter estimate only needs bounded spectral projectors. It makes
no assertion about convergence of unbounded moments for the truncation.

By `geometric_classical`, \(m\) is exactly the sum divided by \(2\pi\)
of the classical integrals from \(a\) to \(t\) of `physicalEnergy` for
the pure momentum launches `UV.launch k s 0 (1 / Real.sqrt k)`.
In the actual readout comparison we put \(a=s\), so each launch uses
the same input oscillator coordinates at the unknown initial area.
This defines `idealGamma S` on the pair of unknown endpoints. It
vanishes at equal areas and has the sign of \(t-s\) for nonempty \(S\).
`cost_reference` reexpresses the integral at a common reference via
the exact transfer. This proves joint continuity without treating
the launch point as known. The infinite scalar and pair estimates
remain uniform on every compact set of positive areas.

Consequently, on the same full compact calibration set, the endpoint
table followed by `idealGamma S` predicts this limiting normalized
geometric change with failure at most \(C_\delta/\sqrt r\).
`spectral_rate` proves that the actual PVM on the input, with its
observable specified by the interval, has failure at most
\(B_\delta/r\) relative to the same quantity. The first is an
endpoint-independent measurement and estimator. The second is a
separate comparison of spectral laws. No simultaneous law, commutation
with the readout, or identification of an individual random PVM
outcome is assumed.

## Necessary cost on every infinite set of parameters

There is a converse for *any* family of finite physical instruments
that consistently estimates the two endpoints, even when the active
sites, preparations and devices change. `Resolves` requires eventual
normalization and uniform reliability for every accuracy and confidence.
For \(K\) infinite, `Resolves.weak` proves that the launch vectors
converge weakly to zero.

For a fixed unit vector \(v\), take many distinct endpoint pairs for
which the propagated copies of \(v\) are all close. This is possible
by compactness and strong continuity. At sufficiently fine resolution
the success sets for those pairs are disjoint, so at least one has
small probability on the reference output. It has high probability
on the actual output. Cauchy-Schwarz on the two parts of the instrument
bounds the overlap of the two inputs, since the evolution preserves it.
Increasing the number of distinct pairs makes the bound arbitrarily small.

Every fixed finite occupation set therefore loses all its probability.
`Resolves.weight_escape` proves this for each bounded band of the free
frequency-weighted occupation. More strongly, for **any fixed** positive
reference and strict test interval, `Resolves.gamma_forward` proves
\(\Pr\{\Gamma\le R\}\to0\) when \(a<t\), and
`Resolves.gamma_reverse` proves \(\Pr\{\Gamma\ge R\}\to0\) for \(t<a\),
for every finite \(R\). These use the finite spectral sublevels of the
actual accumulated mean. `Resolves.expected_weight` and
`Resolves.expected_gamma` give the corresponding lower bounds on
existing finite means in the positive direction. This is a necessity
for consistent two-endpoint recovery, without a claim that the
construction's power of \(r\) is an optimal cost law.

## Verification

`GowdySingle.lean` imports the whole result. Its new dependency tree
contains 62 Lean modules, including the root. The existing direct
imports from outside this group are `GowdyTomography`,
`GowdyBeamLocal`, `GowdyBeamAction`, `GowdyBeamJoint`,
`GowdySpectrumDomain` and `GowdySpectrumPhysical`.

I checked each new module incrementally with Lean 4.24.0 using
`-j2 --trust=0 -DwarningAsError=true`. All 145 `#print axioms` checks
reported only the standard Lean axioms `propext`, `Classical.choice`
and `Quot.sound`. The audit checked that each imported local object
was current with its source and local dependencies. This was a
selective verification against existing compiled imports.
