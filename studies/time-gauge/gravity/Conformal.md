# Extracting spatial gradients from conformal variations of the ADM potential

All statements use the smooth torus configuration region and its local density algebra \(L\). The metric may have off-diagonal components. No equations of motion, spatial invariance assumption or constraint equation is needed.

## Local variation

In [ConformalBase.lean](ConformalBase.lean), `Z f` is the derivation along \((2 f q,0)\) for any local density \(f\). Its defining evaluation theorem `read_Z` identifies it with the differential of the density in the actual smooth configuration space. It commutes with each spatial derivative. In particular, writing \(v=\sqrt{\det q}\), \(\sigma=\sqrt v\), \(C^{ij}=v q^{ij}\),

\[
 Z_f v=3fv,\qquad Z_f\sigma=\tfrac32 f\sigma,\qquad Z_f C^{ij}=f C^{ij}.
\]

[ConformalCurvature.lean](ConformalCurvature.lean) proves `Z_curvature` from the metric inverse, Levi-Civita connection and Ricci variations in [ADMProlongation.lean](ADMProlongation.lean), followed by the local Palatini identity in [ADMPalatini.lean](ADMPalatini.lean). With \(\mathcal R=vR_q\), \(J(f)^i=C^{ij}\partial_j f\), and \(D(f)=\partial_i J(f)^i\), it gives

\[
 Z_f\mathcal R=f\mathcal R-4D(f).
\]

[ConformalExtract.lean](ConformalExtract.lean) allows both smearings to vary and sets

\[
 P_{f,h} = Z_f Z_h-Z_{fh}Z_1-Z_{Z_f h}.
\]

The derivative of the flux is \(Z_fJ(h)=fJ(h)+J(Z_f h)\). Consequently all divergence terms from the evolving smearing cancel, and the exact local identity `polar_curvature` is

\[
 P_{f,h}\mathcal R=4J(f)^i\partial_i h=4C^{ij}\partial_i f\,\partial_j h .
\]

[ConformalMixed.lean](ConformalMixed.lean) takes \(Q=\sum_i q_{ii}\) in the fixed torus chart and \(h=Q/v\). The two identities `extract_curvature` and `mix_curvature` specialize to

\[
\begin{aligned}
 (Z_\sigma^2-Z_v Z_1-\tfrac32 Z_v)\mathcal R &=4 C^{ij}\partial_i\sigma\,\partial_j\sigma,\\
 (Z_v Z_h-Z_Q Z_1+Z_Q)\mathcal R &=4 C^{ij}\partial_i v\,\partial_j h.
\end{aligned}
\]

Here \(Z_\sigma\sigma=\tfrac32 v\) and \(Z_v h=-Q\) account for the last terms. Both gradient expressions still contain the inverse metric density. A fixed Euclidean sum of squares requires a further identity.

## Immunity to local counterterms

[ConformalLie.lean](ConformalLie.lean) first proves \([Z_f,Z_h]=Z_{Z_fh-Z_hf}\) after integration using symmetry of the functional Hessian. Testing against arbitrary fixed smooth spatial factors promotes this to equality of densities. [ConformalLocal.lean](ConformalLocal.lean) shows that \(Z_f a=fZ_1a\) for all \(f\) implies the same rule for \(Z_1 a\), hence \(P_{f,h}a=0\). Every `Ultralocal` density satisfies this rule. In that case the derivative in any direction commutes with multiplication of the direction by any prescribed smooth function. The rule also holds for terms that depend on spatial derivatives of the scalar alone.

[ConformalADM.lean](ConformalADM.lean) checks the sign on the unit-lapse ADM energy at zero momenta. Arbitrary admitted scalar interactions, cosmological term and scalar gradient satisfy the rule above, leaving the **negative** of the curvature result. On \(a-2\mathcal R\) with \(a\) ultralocal the coefficient becomes \(-8\) in both tests.

## Integrated observables and scope

[ConformalIntegrated.lean](ConformalIntegrated.lean) uses the real space of integrated observables from [HJSpace.lean](HJSpace.lean). `action_label` proves that the momentum-defined directional derivative of the integrated observable represented by \(a\) is represented by \(Z_f a\). Periodic Stokes gives \(Z_f\int\mathcal R=\int f\mathcal R\). Theorems `integrated_extract` and `integrated_mix` are the two iterated identities on integrated observables. All averages use normalized torus measure.

The Lean results apply to the project's smooth configuration region. They do not prove extension to continuous positive metrics with weak first derivatives, existence of a multiplier representation, or any common operator-domain hypotheses.

## The force on ADM polynomial waves

Let \(M_a\) multiply by the integrated density \(a\), \(K_N\) denote the mixed kinetic operator, and \(E\) denote the operator \(-i\) times metric dilation \(\delta q=q\). Write \(\operatorname{move}(A,B)=i[A,B]\) and take \(\hbar=1\). [ConformalNormalKinetic.lean](ConformalNormalKinetic.lean) proves on every polynomial wave

\[
 \operatorname{move}(H_1,M_v)=-\tfrac12 E,\qquad
 \operatorname{move}(E,K_N)=-\tfrac32 K_N.
\]

The first identity also holds for \(K_1\) in place of \(H_1\). The second follows from dilation of the kinetic contraction in [HJScale.lean](HJScale.lean), lifted by the polynomial commutator criterion in [MetricCommutators.lean](MetricCommutators.lean). In [ConformalNormalForce.lean](ConformalNormalForce.lean), `force_potential` then gives, for any local potential density \(U\) and \(H=K_1+M_U\),

\[
 -2\operatorname{move}(\operatorname{move}(H,M_v),H)+\tfrac32 H
 = M_{\frac12 Z_1 U+\frac32 U}.
\]

For the actual unit-lapse Einstein–scalar operator, [ConformalNormalMatter.lean](ConformalNormalMatter.lean) proves `normal_force` with right-hand side \(M_{a-2\mathcal R}\), where

\[
 a=3v(2\Lambda+u(\phi))+v q^{ij}\partial_i\phi\,\partial_j\phi .
\]

The scalar gradient contributes with coefficient \(+1\). Its conformal variation uses no derivatives of the smearing, so \(a\) satisfies `NoGrad`. Thus `normal_extract` and `normal_mix` give exactly the two \(-8\) coefficients above.

Strict ultralocality in **all** fields is stronger. [ConformalNormalTest.lean](ConformalNormalTest.lean) defines a test on integrated observables by subtracting the scalar Hessian on the profiles \((fh,1)\) from its value on \((f,h)\). For every strictly ultralocal density this vanishes. The potential Hessian in [DustHessian.lean](DustHessian.lean) detects the gradient term on some profiles at each metric. Hence `no_ultralocal_force` in [ConformalNormalStrict.lean](ConformalNormalStrict.lean) excludes **any** strictly ultralocal replacement for \(a\), even allowing changes of the local representative that integrate to zero.

For comparison [ConformalNormalPure.lean](ConformalNormalPure.lean) subtracts just the scalar gradient multiplier. The resulting force has strictly ultralocal remainder \(3v(2\Lambda+u(\phi))\). This comparison retains the full scalar kinetic operator on the same wave space. No Hilbert completion, symmetry of the generators or physical-state assumption enters these operator identities.
