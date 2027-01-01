# Diffeomorphism jets in the eighth-order chart

The cancellation holds for actual multivariate derivatives. The fourth derivative of the moving lift is sometimes necessary. Two periodic shears give a sharp example even when both are arbitrarily close to the identity.

The namespace is `ADM.DiffJet`. The three-torus results are in `ADM.DiffJet.Three`. The only local dependency outside this group is [PeriodicSpace](PeriodicSpace.lean).

## The cancellation

Write \(J_x^kF\) for the value and all Fréchet derivatives through order \(k\), with mixed directions allowed. Let \(U\) and \(V\) be two-sided inverse jets of \(F\) and \(G\circ F\) at \(x\). They can be actual local inverses. Define the centered polynomial
\[
 P_{F,x}(z)=\sum_{j=0}^k \frac{1}{j!}\,
 D^j U(Fx)[z,\ldots,z]-x,\qquad B(z)=G(Fx+z)-G(Fx).
\]
Then \(J_0^k(P_{GF,x}\circ B)=J_0^kP_{F,x}\). After substituting any \(C^n\) increment \(d\) with \(d(y)=0\), for \(k\le n\le 2k\) the difference of the two \(n\)-th derivatives uses only \(J_y^k d\), \(J_x^k F\) and \(J_{Fx}^n G\). The substitution theorem uses absolute points \(Fx+d\). The constant terms cancel under recentering.

* [DiffJetSymmetry](DiffJetSymmetry.lean) proves full symmetry of the \(j\)-th derivative at \(C^j\) points. [DiffJetPolynomial](DiffJetPolynomial.lean) constructs the finite Taylor polynomial `cut` and proves its exact jet, including vanishing of all higher derivatives.
* [DiffJetInverse](DiffJetInverse.lean) proves uniqueness and cancellation for inverse jets. [DiffJetCoordinate](DiffJetCoordinate.lean) gives `Inverts.centered` and identifies the normalized coefficient \(n![t^n]\) on an affine line with the corresponding derivative on a repeated direction. No convergence of the Taylor series is needed.
* [DiffJetChain](DiffJetChain.lean) uses the full ordered-partition chain rule. In a partition of \(n\) into \(r\) nonempty blocks, each block has size at most \(n-r+1\). For \(r\le k\) the outer jets cancel. For \(r>k\) and \(n\le2k\), every inner derivative has order at most \(k\). [DiffJetGain](DiffJetGain.lean) packages the resulting exact polynomial substitution in `Inverts.substitute`, `Inverts.gain` and `Inverts.depends`.

## Computing the correction without a nonlinear inverse

Take \(L=(DF_x)^{-1}\), set \(p_0(y)=x\), and iterate
\[
 p_{j+1}(y)=Ly+p_j(y)-L\,\operatorname{cut}_k(F,x)(p_j(y)).
\]
The last two terms come from a map with derivative zero at \(x\), so each step recovers one further order of the inverse. [DiffJetAdvance](DiffJetAdvance.lean), [DiffJetIteration](DiffJetIteration.lean) and [DiffJetCanonical](DiffJetCanonical.lean) prove that \(p_k\) is a two-sided inverse through order \(k\). The construction uses only \(k\) steps and one linear inverse.

[DiffJetParameter](DiffJetParameter.lean), [DiffJetFamily](DiffJetFamily.lean) and [DiffJetTables](DiffJetTables.lean) give an analytic function of finite tables of multilinear maps near the jets of \(F,G\) with invertible first derivatives. For these analyticity statements the input space of \(F\) is complete. The table arguments can vary off the locus of symmetric tensors. With
\[
 L_{k,n}(F,x) = D^n\!\left(\operatorname{cut}_k(U,Fx)\circ F\right)_x,
\]
`displacement_eq` and `shift_factor` give the actual identity
\[
 L_{k,n}(GF,x)-L_{k,n}(F,x)
 =\operatorname{shiftTable}_{k,n}\bigl(x,J_x^k F,J_{Fx}^nG\bigr)
\]
for \(1\le k\le n\le 2k\). Each constituent needs \(n\) derivatives of \(F\). The right side extends to inputs with \(k\) derivatives of \(F\). [DiffJetRegularity](DiffJetRegularity.lean) proves classical \(C^r\) regularity in the spatial point for that extension when \(F\) is \(C^{r+k}\) and \(G\) is \(C^{r+n}\). Its `smooth_change` also treats the actual difference when both terms have the required derivatives and the two linearizations stay invertible nearby.

## Smooth torus lifts and the linearization

Use the covering space with period \(2\pi\) in each coordinate. A periodic displacement \(a\) determines a specific lift \(F(x)=x+a(x)\). The chosen lift matters for the mean. [DiffJetThree](DiffJetThree.lean) uses the normalized cell integral from [PeriodicSpace](PeriodicSpace.lean) and defines
\[
 A(F)(x)=\operatorname{avg}a+\sum_{i=0}^2
  8!\,[t^8]\,P_{F,x}\big(F(x+t e_i)-F(x)\big).
\]
`Three.change` computes \(A(GF)-A(F)\) as the mean difference plus three diagonal evaluations of the analytic table above, at \(k=4,n=8\). The mean remains a global term. [DiffJetTranslation](DiffJetTranslation.lean) and [DiffJetOutput](DiffJetOutput.lean) show the result is a smooth periodic vector field for regular lifts. [DiffJetLifts](DiffJetLifts.lean) gives `Inverse.eighth` using the actual smooth periodic inverse lifts. [DiffJetDiffeomorphism](DiffJetDiffeomorphism.lean) and [DiffJetSmall](DiffJetSmall.lean) prove that \(x+t a(x)\) has a smooth global inverse of the same periodic form throughout a neighborhood of \(t=0\) for every smooth periodic \(a\).

[DiffJetVariation](DiffJetVariation.lean), [DiffJetQuadratic](DiffJetQuadratic.lean) and [DiffJetLinear](DiffJetLinear.lean) prove the Fréchet derivative of the analytic table on admissible jet directions. At the identity, every correction to the leading term has a vanishing outer coefficient and at least one vanishing inner block, or is identically zero. Consequently `Three.coordinate_rate` gives an actual pointwise derivative along \(t\mapsto x+t a(x)\),
\[
 \left.\partial_t A(\mathrm{id}+t a)(x)\right|_{t=0}
   =\operatorname{avg}a+\sum_{i=0}^2\partial_i^8 a(x).
\]
[DiffJetModes](DiffJetModes.lean) and [DiffJetSymbol](DiffJetSymbol.lean) prove this derivative multiplies every mode \(w\cos(k\cdot x+\theta)\) by \(m(0)=1\) or \(m(k)=\sum_i k_i^8\) for \(k\ne0\). The proof uses Stokes for the nonconstant means.

[DiffJetCoefficients](DiffJetCoefficients.lean) proves
\[
 \frac{(1+|k|^2)^4}{256}\le m(k)\le 3(1+|k|^2)^4.
\]
`coefficientEquiv` and `diagonal_bounds` give a bijection with two-sided norm estimates on coefficient sequences of orders \(s+8\) and \(s\) for any natural \(s\), with weight \((1+|k|^2)^s\) on the squared norm.

## Sharpness

[DiffJetShears](DiffJetShears.lean) constructs smooth lifts with explicit global inverse lifts obtained by negating the amplitudes,
\[
 F_a(x,y,z)=(x,y+a\sin^4 x,z),\qquad
 G_b(x,y,z)=(x,y,z+b\sin^4 x\sin y).
\]
Every \(F_a\) has the identity third jet at zero. The last component of the mean correction vanishes by Stokes. In the last component the inverse polynomial acts as the identity, since its extra term starts at degree five. On the first axis the new contribution is \(b\sin^4 t\,\sin(a\sin^4t)\). The other axes give zero. [DiffJetLeading](DiffJetLeading.lean), [DiffJetProjection](DiffJetProjection.lean) and [DiffJetShearAxis](DiffJetShearAxis.lean) prove these derivatives directly.

[DiffJetSharp](DiffJetSharp.lean) proves
\[
 \big(A(G_bF_a)-A(F_a)\big)(0)_2=8!\,ab.
\]
For every fixed \(b\ne0\), `Sharp.no_third_jet` rules out a formula depending only on \(J_0^3 F_a\) on any neighborhood of \(a=0\). Over all \(a\), the error of every such formula takes every real value. This proves sharpness of the pointwise local derivative count.

## Boundary of the result

The analytic finite-table result, classical differentiability, exact smooth-lift formulas and weighted coefficient bounds are formalized. A nonlinear Sobolev chart theorem would additionally require a function-space realization, Sobolev product and superposition bounds, composition and inversion for Sobolev diffeomorphisms, and a proof that the pointwise formulas extend with the claimed Fréchet derivatives in those norms. The shear example alone gives no sharpness result for Sobolev mapping norms. No assertion about Gaussian quasi-invariance, a Ramer determinant, or a quantum constraint representation follows here.
