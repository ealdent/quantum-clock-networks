# Three normal deformations of a quantum slice

The normal generators tell us how to move different parts of a spatial slice forward. Their pair bracket should amount to a spatial shift whose value depends on the metric. Can we use that shift inside the next bracket? For this quantization there is an explicit failure, even on two fixed polynomial states. No independent choice of a translation stencil enters the three normals.

## Exact test

Write \(L(A,B)=(AB-BA)/i\) on the common polynomial domain. Set \(c(x)=\cos x_0\), \(H_j(f)=W.\mathrm{action}(\mathrm{normal}\ f,j)\), \(B_j=W.\mathrm{action}(\mathrm{betaShift}\ 1\ c,j)\). At cutoff \(j\), the side length is \(N=2(j+10)+1\), the number of sites is \(M=N^3\), and \(h=2\pi/N\). Define
\[
 E_j=L(H_j(1),H_j(c))-B_j,\qquad
 Z_j=L(H_j(c),L(H_j(1),H_j(c))).
\]
Let \(P\) be [minus the trace of the momentum zero mode](SplitRepeatTrace.lean). The map
\[
 d_r(A)=\frac{\langle\Omega,L(P,\cdot)^r A\,\Omega\rangle}{r!}
\]
tests a fixed linear combination of matrix elements. Its coefficients and vectors are independent of the cutoff. It reads the coefficient of order \(r\) in the translation \(q\mapsto q+tI\).

1. Every fixed polynomial entry of \(E_j\) tends to zero. [The pair theorem](SplitGravity.lean) also allows any fixed list of further commutators with linear fields.
2. [The direct shift test](SplitThreeBeta.md) gives \(d_{22}(L(H_j(c),B_j))=0\) exactly. This makes no statement about its other matrix elements.
3. [The actual commutator](SplitThreeTest.lean) satisfies
\[
 d_{22}(Z_j)=d_{22}(L(H_j(c),E_j))
   =-3M\left(\frac{\sin h}{h}\right)^2 .
\]
Dividing by the number of sites gives a limit of \(-3\). The sign uses the new normal on the left. [The classical identity](SplitADMTriple.lean) has it on the right and includes the variation of the shift.

[The witness proof](SplitThreeWitness.lean) takes the test apart. For each of \(Z_j\) and \(L(H_j(c),E_j)\), some fixed pair \(P^r\Omega,P^s\Omega\) with \(r+s=22\) has entry of magnitude at least \(22!\,3M(\sin h/h)^2/2^{22}\) along a cofinal subsequence. The two pairs can differ. This is a failure of convergence as forms on the original polynomial core. No assumption that the limiting normal is a Hilbert operator enters the argument.

## Origin of the coefficient

* [The divided Leibniz rule](SplitThreeLeibniz.lean) and [degree bounds](SplitThreeReduction.lean) leave only orders \(8+14\) and \(7+15\) in the outer bracket. At order eight the kinetic density is purely quadratic in the momenta. The two highest kinetic terms have an antisymmetric cancellation between the two lapse smearings.
* [The potential](SplitThreeCurv.md) has order at most seven under this translation. Its seventh term integrates to zero against the uniform lapse. Against the cosine it is minus the finite-difference eigenvalue times the transverse metric trace.
* [The sixth-order term](SplitThreeSupport.md) cancels in the antisymmetrized vacuum test by the support of the point splitting. The [remaining contraction](SplitThreeKinetic.md) is \(6\sum_x c_x^2=3M\), before applying the signed eigenvalue. [Combining the terms](SplitThreeInner.lean) gives the claimed result.

## What the counterexample excludes

[Compressing each generator](SplitThreeCut.lean) to the same growing finite occupation spaces used for the clocks preserves every fixed commutator tree eventually on each polynomial input. The [comparison proof](SplitThreeCompare.lean) transfers both the weakly vanishing error and its unbounded response to these finite matrices. A different intermediate-state cutoff needs its own analysis.

Performing a whole lattice Poisson tree first and Wick ordering the result once has a form limit for **every** fixed tree, by `once_converges`. The difference between this procedure and the actual three-normal commutator still has no form limit. Subtracting any convergent sequence of forms from the latter cannot work.

[The low-degree test](SplitThreeLow.lean) is stronger for changes to individual generators. Add any three cutoff-dependent operators whose seventh trace derivative on the outer normal and sixth trace derivatives on the two inner normals are zero **as operators**. The order-22 operator coefficient is unchanged, regardless of how fast the additions grow. This includes all scalar resets. It does not cover changes in the leading coefficients or changes of representation.

These are results for the [particular Lorentzian ADM polynomials, grid and Wick representation](SplitSources.md). Neither an obstruction to all quantum gravity nor a violation of the Jacobi identity follows. [Related work](SplitIteratedSources.md) distinguishes limits of pairs and products in other representations.
