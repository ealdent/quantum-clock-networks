# Shear translations from the unit-lapse Einstein normal

The Lean root `TorusShearLift` proves a local consequence of the ordinary metric principal symbol. It generates every fixed smooth symmetric metric increment \(A(x)\), including nonconstant increments, with the matter field held fixed. Five homogeneous increments descend to a nonzero algebra of functions of exact marked vacuum data modulo residual translations. The averaged inverse metric still has a nonzero commutator on this image.

All names below are in `ADM.Quantum.ShearLift`. The proof uses the smooth three-torus with normalized integral \(I\). It uses neither the clipped continuation nor a frequency cutoff.

## Exact calculation before restricting the metric

Write \(v=\sqrt{\det q}\), \(b=q^{-1}\), \(\tau_A=b:A\), and
\[
 Q_A=I[A:q],\qquad L=I[\det q],\qquad B_A=I[\tau_A],\qquad C_A=I[v\tau_A].
\]
The colon inside these formulas denotes full contraction of the two tensor indices. Smearings are arbitrary fixed smooth tensors in the marked frame. The local labels for these four readings are `position A`, `squareDensity`, `inverse A` and `density A`. For \(X_F G=\Gamma_1(F,G)\), the actual DeWitt kernel gives
\[
 X_L q=-vq/2,\qquad X_{B_A}q=v^{-1}(\tau_Aq/2-A),\qquad
 X_{C_A}q=\tau_A q/4-A .
\]
All three scalar velocities vanish. For example \(dB_A\) has metric covector \(-bAb\). Applying the kernel \(P\mapsto v^{-1}(qPq-(q:P)q/2)\) gives the middle formula. Differentiating the fields, including the dependence of the kernel on the metric, gives
\[
 [X_L,X_{B_A}]q=-5A/4+3\tau_A q/4,\qquad
 \partial_A=\frac47\big([X_L,X_{B_A}]-3 X_{C_A}\big).
\]
Here the bracket on functions is \(X_LX_{B_A}-X_{B_A}X_L\). `field_bracket` proves the vector identity. `gamma_translation` proves its application to any integrated local label by cancellation of the symmetric Hessian. This includes labels with spatial derivatives, hence the derivatives of a nonconstant \(A\) are retained. `translation_inverse` gives \(d B_D[A]=-I[D:bAb]\).

## Getting the inverse directions from the metric itself

It suffices to start with the linear metric readings and the integrated determinant. No inverse or fractional volume observable needs to be supplied. Let \(E_{ij}=(e_{ij}+e_{ji})/2\), \(Q_{ij}(f)=I[fq_{ij}]\), and take \(a=i+1,\ b'=i+2,\ c=j+1,\ d=j+2\) modulo three. `metric_cell` and `cofactor_eval` give
\[
 I[f v b^{ij}] =
 \Gamma_1(Q_{ad}(f),Q_{b'c}(1))-
 \Gamma_1(Q_{ac}(f),Q_{b'd}(1)).
\]
Sum using \(f=A_{ij}\) to obtain \(C_A\). To get the bare inverse, `assemble_inverse` proves
\[
 B_A=-\frac45\sum_{i,j}
  \Gamma_1\!\left(C_{E_{ij}},\Gamma_1(C_A,Q_{ij}(1))\right).
\]
In fact the inner reading has density \(\tau_Aq_{ij}/4-A_{ij}\). Applying \(X_{C_{E_{ij}}}\) gives \(((bAb)^{ij}q_{ij}-\tau_A(E_{ij})_{ij})/4\) before summation. The first contraction is \(\tau_A\), and \(\sum_{ij}(E_{ij})_{ij}=6\). Both off-diagonal orders count with weight one half. This trace accounts for the factor \(-4/5\).

## What is forced on a common operator domain

In units \(\hbar=1\), put \(\delta_U V=i[U,V]\), and \(R_F=\delta_K M_F/2\) for the ordinary unit-lapse normal \(K\). The operator `generate` is
\[
 P_A=\frac47\left(\delta_{R_L}R_{B_A}-3R_{C_A}\right).
\]
`Tests.action` needs just five half double commutators on the indicated input \(x\). These use the ordered pairs \((L,x),(B_A,x),(L,X_{B_A}x),(B_A,X_Lx),(C_A,x)\). Only a partial real-linear representation of integrated readings is used. Jacobi forces \(\delta_{P_A}M_x\) to represent \(\partial_A x\). In particular `Tests.position` gives \(I[D:A]\mathbf1\) on \(Q_D\). This conclusion leaves terms commuting with the readings undetermined.

`MetricRule` instead starts with \(Q_D,L\) and the principal rule whenever both readings act. `densityOp`, `inverseOp` and `build` are explicit finite expressions in these inputs. The principal rule constructs the intermediate readings. `actual_rule` verifies the hypotheses on the existing ADM polynomial wave space. There `actual_build` gives exactly \(-i\partial_A\) for every scalar interaction and cosmological constant, with no extra multiplication term. `momentum_commute` checks commutation of two such translations. Symmetry, if imposed on the input operators, passes algebraically to `build` by `build_sym`.

For \(\hbar>0\) take \(K=H_1/\hbar^2\) in the principal rule and multiply the generated momentum by \(\hbar\). `actAt_scaled` converts the result to \((i/\hbar)[P,\cdot]\). `polynomial_rate` gives the derivative rule for a sharp position with unit rate. `weak_hbar` bounds the weak action at a vector with finite adjoint action by
\[
 |\langle Jx,J\delta_P U x\rangle|
 \le \hbar^{-1}\big(\|P^*Jx\|+\|JPx\|\big)\|JUx\|
\]
for symmetric \(U\), where the adjoint vector means any realizing vector for the indicated functional. A compressed POVM need not preserve polynomial products. Applying the derivative rule directly to such an effect requires separate compatibility of the compression.

## Exact marked vacuum data

In `atlas_deriv` the variation is \(A=e^{2r}\mathrm{frame}(x)\) at the launch point. It differentiates arbitrary wave evaluations along the existing infinite chart, including inhomogeneous TT tests. A general variation need not preserve the residual charges. A homogeneous shear does preserve them. `shear_vacuum` verifies the exact constraints along the short shear line at fixed log scale \(r\) by the chart's vacuum criterion.

For \(A_i=\) `TorusModuli.basis i`, set \(Y_i=e^{-2r}Q_{A_i}\), \(P_i=e^{2r}P_{A_i}\). Then \(Y_i\) reads the actual homogeneous component, even on a metric with infinitely many excited waves. `MetricRule.sharp` gives \(\delta_{P_i}Y_j=\delta_{ij}\mathbf1\). The variable-scale variant `MetricRule.normalized` only needs \(S=Q_\delta/3\), \(SY_j=Q_{A_j}\) and \([S,Y_j]=0\). It gives the same rate for \(SP_{A_i}\), without inverting \(S\).

`Slice.Space u r` consists of restrictions of the original polynomial waves to chart data satisfying the full vacuum equations at scale \(r\), constant on translated metric representatives. The shear line is tangent to these data and commutes with spatial translation. Equality on all representatives implies equality of shear derivatives. This proves descent independently of the chosen wave representatives. `Slice.momentum_deriv`, `Slice.ccr`, `Slice.qq` and `Slice.pp` give five genuine canonical pairs on the image. `Slice.one_ne` checks nontriviality at the chart center. For a constant test tensor \(D\), `Slice.inverse_rate` gives
\[
 i[P_i,I[D:b]]=-e^{2r} I[D:b A_i b]
\]
as multiplication on this image. Taking \(D=A_i\) and evaluating on the constant at the isotropic center gives \(-e^{-2r}\), so `Slice.inverse_noncentral` rules out replacing this averaged structure coefficient by a scalar.

## Positivity boundary

The image so far is an algebraic domain. `Slice.momentum_one` and `Slice.symmetric_null` show that symmetry of even one uncorrected shear derivative forces any linear Hilbert realization to kill the constant. This follows by testing the canonical relation on that single vector. A commuting drift \(T\) changes the conclusion. If \(P_i+T\) and \(Y_i\) are symmetric, the constant has norm one and its position excitation has norm at most the chart radius \(t\), `Slice.drift_bound` gives \(1\le 2t\|JT\mathbf1\|\). The position norm bound is a hypothesis on this realization.

No proof here sends the normal itself through the restriction, identifies a sharp position with an anti-Wick effect, or produces a positive simultaneous kernel for arbitrary slicings. The vacuum equations in `Slice.data` are the classical chart constraints. The shear operators arise from the unreduced quantum symbol on polynomial tests.

Each of the fourteen modules was checked individually with `lean -j2 --trust=0 -DwarningAsError=true`. The 65 printed axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.
