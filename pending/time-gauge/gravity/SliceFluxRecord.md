# What a curvature detector learns when the slice moves

Consider a marked three-torus with the de Sitter background and the two radiative polarizations in [SliceFlux](SliceFlux.md). Access to two calibrated pulse orders lets an observer distinguish the proper time graph and the signed expansion constant in this family. The test uses derivatives of probabilities and arbitrary smooth spatial profiles. The state of the radiation can be unknown.

Three separate Lean conclusions are useful.

* [`hypersurface`](SliceFluxHypersurface.lean) is the full lapse and shift relation for **strong derivatives of curvature readings**. It includes the inverse metric of a tilted slice.
* [`infer_eq`](SliceFluxInfer.lean) gives the integral of any component of that inverse metric against any smooth weight. Four reference quadratures per component suffice for this calculation.
* [`same_record_iff`](SliceFluxRecord.lean) identifies the background parameter and every graph height using only two signed reference momenta. The second normal response distinguishes changes in the scale that cancel out of the antisymmetrized result.

Import `SliceFluxRecord` in the verification environment. The names below live in `ADM.Slice.GraphFlux` and its `ProperNormal` namespace. The independent [classical transport result](SliceFluxDeform.md) is in `SliceFluxDeform`.

## What is being varied

Write \(T(x)\) for conformal graph height, \(W=1/a(T)\), \(n=dT\), \(\rho=\sqrt{1-|n|^2}>0\). Smooth fields are periodic. Electric and magnetic slots refer to a **fixed background tetrad** and carry the scale normalization in [SliceFlux](SliceFlux.md). Each of the 18 real test components transforms as a density when the marks move. We assume access to arbitrary smooth rescaled tests, a calibrated spatial frame, an oriented unit normal, relative pulse phase and a pulse reference held fixed as the graph moves.

Let \(A_T=1-K(n)\) be the flux matrix and \(C=\sum_i\partial_i K_i\) act on a test pair. For an ordinary coordinate density \(F\) the field vector is
\[
  S_T(F)x=\Phi_T(A_T^{-1}F)x .
\]
The inverse removes the extra flux weight in the mode integral. `sample` includes the isometric inclusion in the ambient Fock space. It acts on every finite-particle vector, allowing infinitely many occupied momenta across a superposition.

For a graph velocity \(M\) at fixed spatial coordinates and test velocity \(D\), [`sample_deriv`](SliceFluxSample.lean) gives
\[
 \left.\frac{d}{ds}S_{T+sM}(F_s)x\right|_0
   = S_T\!\left(D+C(M A_T^{-1}F)\right)x.
\]
Here the hypotheses on \(F_s\) are those in [`Tangent`](SliceFluxTangent.lean). The term \(K(dM)\) from the changing inverse combines with the curl by the product rule. In flux coordinates the corresponding derivative test is \(G'-M A_T^{-1}(-CG)\). Parallel test transport cancels it.

The proof needs more than a derivative at each momentum. [`uniform_decay`](SliceFluxUniformDecay.lean) iterates the skew evolution and the Bessel estimate on the moving family. Six powers of frequency suffice to bound each differentiated creation coefficient by \(c/|p|^4\) near the starting slice. The constant is uniform over momenta on that neighborhood. [`quantumTerm_bound`](SliceFluxTerms.lean) supplies a second constant depending on the core vector. [`action_deriv`](SliceFluxStrong.lean) differentiates the sum in Hilbert norm. The [mixed derivative](SliceFluxSecond.lean) uses the same argument on the first derivative, including the variation of the inverse. Two vertical height variations [commute](SliceFluxOrders.lean).

## Why normal variations fail to commute

For proper lapse \(M\) and shift \(X\), the [normal calculation](SliceFluxNormal.md) gives height velocity \(b_M=W\rho M\) and mark velocity \(V_M=X+WMn/\rho\). The event moves in conformal time at \(WM/\rho+X\cdot n\). Treating \(M\) as a vertical advance would give a different algebra. The detector density changes by
\[
 P_V F=-\sum_i\partial_i(V^iF).
\]
[`drag_dual`](SliceFluxDrag.lean) checks the sign by integration by parts. During the first motion, the second lapse is advected, the second shift is pushed forward, and \(W\) changes at rate \(W'b_M\). The second density velocity acquires \(P_{\delta_M V_N}F+P_{V_N}P_{V_M}F\).

[`readTwice`](SliceFluxSecond.lean) uses the actual iterated norm derivatives in the affine two-parameter family
\[
  \big(T+s b_M+t(b_N+s B),\ F+sD+t(E+sJ)\big).
\]
\(B,J\) are the mixed derivatives just described. The outer derivative acts on the inner one. In this convention [`ordered_sub`](SliceFluxOrderShift.lean) and [`nextV_sub`](SliceFluxCombined.lean) give
\[
 \delta_{M,X}\delta_{N,Y}-\delta_{N,Y}\delta_{M,X}
 =\delta_{\,Y\cdot dM-X\cdot dN,\ [Y,X]+q^{-1}(N\,dM-M\,dN)}
\]
on the readings, with \([X,Y]=X\cdot dY-Y\cdot dX\). The two second derivatives of the function of graph and test cancel. The variation of the directions survives. \(q^{ij}=W^2(\delta^{ij}+n_i n_j/\rho^2)\) is supplied by the induced geometry of the background.

## An operational test of that coefficient

Let \(i=(p,d,b)\) specify a nonzero signed momentum, one polarization and cosine or sine. Write \(L_i(T,F)=\operatorname{avg}(F\cdot W_i(T))\), with normalized torus volume. Take the pulse \(A\) of strength \(r\) for the ordinary test and a reference \(B\) on a fixed admissible graph. The reference is the opposite quadrature **in flux coordinates**, at strength \(1/|p|^3\) for cosine readout and \(-1/|p|^3\) for sine. For each unit input, the squared norms of the two maps \((AB\mp i BA)/2\) sum to one. [`quadrature_pulse`](SliceFluxProbe.lean) and [`port_sq`](SliceFluxPort.lean) yield
\[
 AB=e^{-2ir L_i(T,F)}BA,\qquad
 p_+(r)=\tfrac12(1+\sin(2rL_i(T,F))).
\]
The reference calibration fixes the sign. The pulse order in a superposition and the order of two geometric deformations are distinct experimental settings. [`port_slope`](SliceFluxReading.lean) gives \(p_+'(0)=L_i\) on **any** normalized state. [`repeated`](SliceFluxRepeat.lean) passes both graph derivatives through the corresponding continuous real coordinate of the vacuum response. No measurement of a complex vector is assumed here.

Set \(M=\sin x_j\), \(N=\cos x_j\), both shifts zero. Then \(N\,dM-M\,dN=dx_j\). Let \(\Delta_{p,b}(F)\) be the resulting difference of ordered mixed derivatives of \(p_+'(0)\), always using polarization zero. For \(X^l=q^{lj}\), the phase derivative is controlled by
\[
 \ell_p=p\cdot X-|p|X\cdot n .
\]

Choose \(F_{p,b}\) to be the signed electric and magnetic polarization pair times \(f\sin(|p|T-p\cdot x-b\pi/2)\), \(b=0,1\), held as the starting density. The pair has squared norm four. The two squared trigonometric factors add to one. [`pairPort_eq`](SliceFluxAperture.lean) and [`infer_eq`](SliceFluxInfer.lean) prove
\[
 \frac18\sum_{b=0,1}\left(\Delta_{e_i,b}(F_{e_i,b})-
   \Delta_{-e_i,b}(F_{-e_i,b})\right)
  =\operatorname{avg}(q^{ij}f).
\]
Both the slope term in \(\ell_p\) and the variation of the scale have canceled. The equality holds for every smooth \(f\). A different candidate \(Q\) would fail on a test proportional to \(q^{ij}-Q^{ij}\) in a differing component. [`measured_inverse`](SliceFluxInfer.lean) checks that the identified field contracts with the induced metric to the identity. Separately, [`motion_injective`](SliceFluxIdentify.lean) shows that the original strong vacuum responses distinguish all four velocity components.

## Recovering the clock graph and the sign of expansion

The last prescription uses \(T\) in the initial mask. The test in [`SameRecord`](SliceFluxRecord.lean) instead compares measurements on the same ordinary profiles. Each profile is a smooth scalar \(f\) times the known pair of polarizations for one signed momentum. There are four comparisons, each with both quadratures and **all** smooth scalar masks.

1. At \(p=(1,0,0)\), match the unperturbed pulse slopes.
2. At \(p=(1,1,0)\), do the same. The two frequencies are \(1,\sqrt2\). Equality in both channels implies [pointwise equality of conformal times](SliceFluxGraphRead.lean), with no period restriction.

3. At the first momentum, match the first variation along a unit proper lapse. Its signed phase factor is \(W(n_1-1)/\rho\), with \(n_1\) the slope in that direction. Strict spacelikeness keeps it nonzero for \(W>0\). The two quadratures [determine \(W\)](SliceFluxScaleRead.lean).
4. At that same momentum, compare two successive unit normal variations. When \(T,W\) agree, the difference equals a first response with multiplier \((W'_1-W'_2)W\rho\). This [determines the derivative](SliceFluxScaleChange.lean). Antisymmetrizing this repeated normal variation would erase the signal.

For the flat-slicing de Sitter family \(W'=-H,\ H=-c/4\). In the chosen time convention, \(T=-e^{-H\tau}/H\) for \(H\ne0\), and \(T=\tau,\ W=1\) for \(H=0\). [`same_record_iff`](SliceFluxRecord.lean) proves that equality of records is equivalent to equality of **both** \(c\) and \(\tau(x)\), even for different unit inputs. This is identifiability with a fixed phase reference. The normalization of time, the reference and the ability to perform unit proper advances are inputs.

The observations are probability derivatives. No finite count of repetitions gives an exact derivative. The theorem does not guarantee a uniform noise tolerance over the class of smooth profiles or over unbounded time.

## Boundary of the result

This calculation distinguishes the geometry of embeddings from the gravitational constraint representation. [Blohmann, Fernandes and Weinstein](https://arxiv.org/abs/1003.2857) analyze the geometric bracket. [Blohmann, Schiavina and Weinstein](https://arxiv.org/abs/2201.02883) address the constraint algebra on an extension of Einstein initial data, and [Bojowald, Duque and Shah](https://arxiv.org/abs/2410.18807) study off-shell phase-space issues. [Höhn, Russo and Smith](https://arxiv.org/abs/2308.12912) treat quantum hypersurfaces in parametrized scalar field theory in two spacetime dimensions.

Here the background is fixed in each experiment. Its induced inverse metric depends on the embedding and participates in the bracket. It does not fluctuate with a quantum gravitational field. There is no off-shell ADM Hamiltonian on the radiation core in this calculation. The common Fock space, prescribed de Sitter family, marked profiles, signed phase standard and access to controlled exchanges are real restrictions. On the torus the individual pulses may carry spatial momentum. The [neutral nonlinear chart](TorusCanonicalInstall.md) has its own calibration and resource limits. Identifying a clock graph in this setting leaves open whether the full quantum constraints give an observer these resources.
