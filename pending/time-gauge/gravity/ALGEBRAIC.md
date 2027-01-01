# Why changing the inner product alone fails

Take the full complex polynomial domain \(\mathcal P\) of the [metric calculation](LORENTZIAN.md). The shift \(S_{NM}\) acts by \(-i\) times the derivative along the Lie displacement of the metric and scalar by \(q^{-1}(N\,dM-M\,dN)\). The inverse metric is evaluated **before** the derivative acts on the test. This ordering, the torus and the domain matter.

**Result.** For any endomorphisms \(A_N\) of this common domain with \([A_N,A_M]=i S_{NM}\),
\[
 \sum_{N,M}\operatorname{ran}[A_N,A_M]=\mathcal P.
\]
Consequently there is no nonzero functional, even in the algebraic dual, satisfying \(\ell(A_Np)=c_N\ell(p)\) for all lapses and all tests. This includes \(c_N=0\), any vector-valued target and the actual interacting normals. There is no nonzero sesquilinear form making them all symmetric, even an indefinite or degenerate one. The [forward lapse proof](AlgebraicForward.lean) requires only strictly positive lapses for the ADM family. The weak obstruction below allows the Hilbert space to vary.

## Local calculation

Use the normalized integral \(I\). For a real smooth window \(B\) and \(f=\sin x^0,\cos x^0\) let
\[
 S_f=S_{B,Bf},\quad Q_f=I[fq_{00}].
\]
The lowered shift is \(B^2df\). In the Lie derivative of \(q_{00}\), the two connection terms cancel in the sum weighted by \(f\) because \(\sum f\,df=0\). The derivative terms give \(-2B^2\). Therefore, if \(S_f p=0\) for the two functions,
\[
 \sum_f S_f(Q_fp)=2i\,I[B^2]p .
\]
See [AlgebraicCoordinate](AlgebraicCoordinate.lean) and [AlgebraicPair](AlgebraicPair.lean).

A separate proof uses only prescribed shifts along the first coordinate. Put \(v=\sqrt{\det q}\), \(a=v^{-1}\partial_0v\). The variation of \(a\) along \(t\partial_0\) is \(\partial_0(ta+\partial_0t)\). For \(T_f=D_{B^2f\partial_0}\), the same two functions give \(\sum_f T_f(I[fa]p)=i I[B^2]p\) when \(T_f p=0\). Thus the prescribed spatial constraints alone also exclude a nonzero invariant dual on this domain. [AlgebraicSpatial](AlgebraicSpatial.lean) and [AlgebraicAxis](AlgebraicAxis.lean) use the actual volume derivative.

## From one window to all polynomials

For a degree bound \(d\), choose \(d+1\) disjoint nonzero windows \(B_j\) and cutoffs \(b_j\) equal to one on their respective windows. Split *each* local integral by \(1=\sum b_j+(1-\sum b_j)\). Each product uses at most \(d\) windows and leaves at least one free. A local variation supported inside that free window kills the product. [AlgebraicSupport](AlgebraicSupport.lean) proves the locality assertion including spatial derivatives. [AlgebraicCover](AlgebraicCover.lean) implements the expansion as induction on subspace membership. This argument needs no assumption of a unique polynomial presentation.

The paired identity now puts each product in the span of shift images. For a pairing of two polynomials use \(d+e+1\) windows, where \(d,e\) bound their two degrees. Moving the two operators across the form reverses their commutator. When the first factor is untouched, the pairing vanishes against each shift image. Apply the identity to the second factor. [AlgebraicDual](AlgebraicDual.lean) and [AlgebraicForms](AlgebraicForms.lean) establish both conclusions. The choice of \(B\) depends on the product. Two fixed lapses alone have not been shown to exhaust the whole space.

## Quantitative test of a symmetric cutoff

The [weak result](AlgebraicWeak.md) permits a linear identification \(j_a\) into a different inner product space at each cutoff \(a\). For each pair of strictly positive lapses, compare diagonal matrix elements of the commutator with \(i\langle j_ap,j_a S_{NM}p\rangle\), using the **same** identification on the right. If their difference tends to zero on every polynomial and the approximating diagonals have zero real part, then \(\|j_ap\|\to0\) for every fixed polynomial. Only the real part of the difference is needed.

For **any spatially invariant** \(p\), [AlgebraicFour](AlgebraicFour.lean) makes the test numerical. For each \(f=\sin x^0,\cos x^0\), take \(N=1\), \(M=2+f\), \(p_f^\pm=p\pm Q_fp\). Set \(T_f(r)=i\langle jr,j S_{1,2+f}r\rangle\). The identity above at \(B=1\) gives
\[
 \sum_f \left[T_f(p_f^+)-T_f(p_f^-)\right]=-4\|jp\|^2.
\]
Any four purely imaginary diagonal predictions therefore incur absolute error at least \(\|jp\|^2\) on at least one of these **unnormalized** probes. This includes the difference of the two inner products of first images, so products of unbounded operators need never be formed. Set \(p=1\) and \(\|j1\|=1\) for the unit error floor. The four probes need not themselves be invariant. The result assumes their availability in the tested domain.

[AlgebraicTwist](AlgebraicTwist.lean) separately excludes an exact repair by adding an arbitrary scalar multiple of the identity to each commutator, even allowing the two adjoint families to have different scalar terms. On a free window a scalar eigen-equation either forces the chosen amplitude to vanish directly or has zero scalar and admits the paired argument.

## Scope

This uses the algebraic dual in the sense of linear functionals on the specified common tests. In particular every map into that dual with image annihilating all \(A_N\) is zero. [Giulini and Marolf, pp. 5–8](https://arxiv.org/pdf/gr-qc/9812024#page=5) discuss the role of the test space and rigging map for Lie groups. [Marolf, §3.2](https://arxiv.org/pdf/gr-qc/0011112#page=6) discusses the difficulty posed by structure functions. The proof here uses neither a group-averaging formula nor a uniqueness result for structure constants. A different placement of the structure function, a change in the test space, a non-scalar correction or a reduction before quantization changes the problem.

A useful comparison is the [restricted connection domain](CHERN.md). It excludes the coordinate tests used here and has a nonzero dual. The [single-normal result](WeightHalf.md) gives an independent obstruction if positivity on squares of test functions is requested. This latter condition on a functional differs from positivity of a physical pairing.
