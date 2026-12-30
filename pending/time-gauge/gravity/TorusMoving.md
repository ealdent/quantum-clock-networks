# Quantum time along a moving Einstein geometry

A neutral quantum state can follow a classical gravitational wave in this chart. A single finite measurement on that state can then estimate signed elapsed log scale and the proper time of a specified observer. There are three different results.

* [The propagation theorem](TorusMovingPropagation.lean) allows a smooth reduced Hamiltonian path with infinitely many nonzero Fourier modes. It assumes quantitative control of its velocity. The test states and the Hamiltonian include the whole tower.
* [The helical clock](TorusMovingClock.lean) supplies its own nonconstant Einstein path and its required velocity estimate in Lean. The example has a spatial symmetry.
* [The stripe clock](TorusMovingInhomogeneous.lean) has opposite signs of a spacetime curvature invariant at two positions throughout a nonzero interval. The quantum conclusion, the measurement and the geometry are checked in Lean **given** a suitable development. Existence for this example needs an additional analytic argument.

The reduced quantum dynamics uses [log scale as a chosen coordinate](TorusClip.md), a marked three-torus, vacuum Einstein gravity with \(\Lambda=3c^2/16>0\), and a local bounded extension of the Hamiltonian. The theorem concerns the semiclassical limit of this quantization. It leaves open how to obtain the same predictions in an unreduced theory for arbitrary slicings. The observer, calibration, initial orbit and orientation are part of the experiment. See [the reversal analysis](TorusReversal.md) for the ambiguity without an orientation reference.

## Precise statement

Open `ADM.Quantum.Motion.Moving`. Fix an atlas about \(s\) on the branch \(c\ne0\). For every sufficiently small radius \(a>0\), the theorem `correspondence` chooses a single clipping window before any path, polarization frame, state or detector. Take a [segment](TorusMovingFlowSegment.lean) \(\gamma\) on \((-\varepsilon,\varepsilon)\), with
\[
 \gamma(t)=(s+t,q(t),p(t)),\qquad
 0\le T\le a,\quad T<\varepsilon,\quad
 \|(q(t),p(t))\|\le a/4\quad(|t|\le T).
\]
It solves the reduced Hamilton equations and is smooth in the strong chart norm. A sufficient [speed condition](TorusMovingWidth.lean) is
\[
 \sup_{|t|\le T}\ \sum_j K_j^6
       (|\dot q_j(t)|+|\dot p_j(t)|)<\infty
\]
in the **stored** coordinates. The physical amplitudes carry the extra envelope \(b_j=\exp(-|k_j|_1-|k_j|_2)\). Uniform analytic decay with any surplus width suffices, as does a uniform \(K_j^{-10}\) bound on both stored velocities. Finite support of the reference velocity is sufficient. Smoothness in a space of bounded sequences by itself gives no such sum.

For every frame and shear width, let \(Z(t)\) be the corresponding unscaled canonical label. Take any normalized family of neutral states localized at the translation orbit of \(Z(0)\) in the sense of `Packet.Localized`. Evolve by the full physical propagator at Planck scale \(h>0\). As \(h\downarrow0\), uniformly on the whole of \([-T,T]\),

1. the Husimi integrals of every fixed bounded continuous test tend to the Haar average of that test over the orbit of \(Z(t)\),
2. a continuous bounded invariant detector, quantized at the corresponding scale, acts on the evolving vector as its classical value up to a norm error tending to zero.

This tests the product topology. The theorem does not bound moments of arbitrary unbounded fields, let tests resolve progressively shorter wavelengths, or assert Hilbert norm convergence of the state to a single coherent vector. The quantum propagator is independent of the reference chosen for the proof.

## Which limits solve Einstein's equations?

Exact quantum neutrality by itself permits classical charge to escape to arbitrarily high mode numbers. [The launch theorem](TorusMovingFlow.lean) controls this ambiguity. For widths matched at launch, let \(B\) bound the limsup of the initial scaled mean linear-frequency occupation. The infimum over all localized neutral launches that propagate is attained and equals
\[
 B_{\min}=\operatorname{freeAt}(\gamma(0))
                      +|\operatorname{charge}_u(\gamma(t))|_2 .
\]
The time in the charge term can be any observation time because the charge is conserved. The exact threshold is a statement of existence of a family, with no demand that an arbitrary family minimize this cost. The budget at launch does not bound the later ultraviolet spectrum.

If a family achieves the free cost, the classical Hamiltonian lift satisfies the full vacuum constraints. The marked spacetime then obeys
\[
 \operatorname{Ric}(g)=\tfrac{3c^2}{16}g
\]
throughout the open lifetime. This implication, `Segment.einstein_of_budget`, needs neither `Speed` nor a quantum propagation hypothesis. In the other direction, the exact vacuum constraints permit preparation by projected coherent packets. The [charge analysis](TorusSymbol.md) explains the choice of budget. Here and below “vacuum constraints” refers to classical gravity without a matter source. It places no requirement that the input be the Fock vacuum.

## Proof of transport

For two data \(d,z\) of common log scale \(r\), use a relative Hamiltonian with a correction for the five constant pairs,
\[
 E(d,z)=e^{-r}\big(H(d)-H(z)-DH(z)[d-z]\big)
             +\sum_{j=1}^5(|\Delta q_j|^2+|\Delta p_j|^2).
\]
The reduced generator of log-scale evolution has the additional factor \(-4/c\). The comparison works for unrestricted pairs in a small window, including ones with different nonzero translation charges.


A direct estimate in the strong chart norm would require control of derivatives that the energy does not pay for. Four estimates close this gap.

1. [Coercivity](TorusMovingCoercive.lean) controls the \(H^1\) displacement of the configuration and the dual \(H^{-1}\) displacement of the stored momentum, with physical envelopes included. [The upper estimate](TorusMovingUpper.lean) costs the square of a stronger size \(S\), measuring two configuration derivatives and the free momentum in \(L^2\). The kinetic estimate keeps the correction for the trace and shift equations.
2. Move both endpoints with the reference velocity. [The derivative in this direction](TorusMovingMaterial.lean) costs \(C\sqrt E S\). [Exponential decay](TorusMovingTail.lean) gives \(S\le C\sqrt E\log(D/E)\) after enlarging \(D\). The estimate is continuous at coincidence.
3. Differentiating the clipped symbol introduces additional factors at modes where clipping is active. Test the relative Hamiltonian at positive and negative coordinate increments of size \(a\). Its exact remainder identity and the preceding upper estimate bound the directional slope times \(b_j\) by \(C(E+K_j^4 b_j^2)\). Activity against an interior reference forces \(b_j^2\le C K_j^2 E\). This is where the sixth power in the speed condition enters.
4. The antisymmetry of the canonical bracket cancels the paired wave gradient differences. The constant-pair correction contributes order \(E\).

The resulting [transport inequality](TorusMovingTransport.lean) is
\[
 \left|\partial_t E+\{E,H_{\rm clip}\}\right|
                 \le C E\log(D/E).
\]
At the quantum level the commutator error vanishes with \(h\). Osgood comparison transports concentration, and averaging over the residual translation group identifies the orbit law. There is also a [classical consequence](TorusMovingUnique.lean). For a smooth reference and a weak competitor satisfying the indicated scalar tests, the comparison gives \(E(t)\le D(E(0)/D)^{\exp(-PR)}\) for \(|t|\le R\le T\). This implies uniqueness from the same data in either time direction without the summable-speed condition.

## A measurement and two applications

Use a bounded invariant detector taking a continuous strictly increasing value \(f(t)\in[-1,1]\) on this trajectory. At fixed \(h\) the [readout](TorusMovingRead.lean) uses a single binomial POVM with \(n+1\) outcomes, \(n=\lfloor1/h\rfloor+1\). For detector operator \(A_h\) and unit vector \(\psi\), the probability that the bin value differs from \(f(t)\) by at least \(\delta>0\) obeys
\[
 \delta^2 \Pr(\mathrm{error})\le
 \|(A_h-f(t))\psi\|^2+1/n .
\]
Invert the calibrated value after projecting into its range. The same outcome estimates \(t\) and any continuous function of \(t\) with vanishing error probability uniformly on the interval. Such a second estimate uses the known solution.

* **Helix.** `helical_clock` constructs solutions for arbitrarily small nonzero initial kicks \(p\). A signed amplitude, read through two polarizations, is locally monotone. The intrinsic slice scalar curvature becomes strictly negative everywhere for small positive \(t\). The normal proper duration starts at rate
  \[
    \tau'(0)=4/\sqrt{c^2+(16/3)e^{-6s}p^2}<4/|c|.
  \]
  This example has nonzero wave coefficients but admits a spatially homogeneous description.
* **Stripe.** Set \(H=-c/4\), \(0<|p|\le1/40000\). Given the segment and speed bound, `stripe_clock` allows any fixed finite sensor covering the launch sites. Before rescaling the detector, the launch slope is \(H^2e^s[6/(6+p^2/2)]p^2\). The coordinate line through the crest is timelike on the same small interval. Its signed proper time starts at rate \(6/(6+p^2/2)/|H|<1/|H|\). The spacetime Weyl contraction is positive at the crest and negative at the node there. Marked points are supplied when specifying the quantity to estimate. Translation-invariant measurements do not locate an absolute crest. On a contracting branch increasing log scale runs backwards relative to future cosmic time.

See the [energy estimates](TorusMovingEstimates.md), [propagation and launch details](TorusMovingDynamics.md) and [worked examples](TorusMovingExamples.md) for the hypotheses and proof components.
