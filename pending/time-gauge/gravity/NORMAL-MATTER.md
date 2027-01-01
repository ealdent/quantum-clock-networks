# Recovering the scalar momentum and its gradient from one normal

There are two results here. One applies to other representations with the stated commutators. The other uses the action on the polynomial waves of this project. Both use the ordinary unit lapse.

## What must a representation preserve?

Use \(v=\sqrt{\det q}\), \(b=q^{-1}\), \(I\) the normalized coordinate integral on the three-torus and \(\delta_A X=i[A,X]\). On a common invariant vector space take a normal \(H\), four position readings
\[
 V=I[v],\qquad L=I[v^2],\qquad T=I[\mathrm{tr}\,q],\qquad W=I[1/v]
\]
and \(Q_f=I[f\phi]\) for smooth real \(f\). Here \(L\) is an integral of a square. All five types of positions and \(H\) are symmetric for the proposed positive semidefinite form. The form need not be faithful.

Write \(K_a=\delta_H a\), \(C=\tfrac23\delta_{K_L}H\), \(P_f=\delta_C Q_f\). The kinetic input on labels is
\[
 \delta_{K_a} b = 2 M_{\Gamma(a,b)}
\]
where \(M\) represents integrated labels and \(\Gamma\) is the [ordinary kinetic contraction](NormalSymbol.lean). Only the arguments listed in [Kinematics](NormalMatterBase.lean) and [PrincipalForce](NormalMatter.lean) are tested. Label equalities up to a real factor must be respected, and \(M_1=1\). In particular \(\delta_{K_a} Q_f=0\) for the four metric probes. Since \(\delta_{K_{Q_f}} Q_h=I[fh/v]\) and \(\delta_{K_L}(1/v)=3/2\), Jacobi gives
\[
                         \delta_{P_f} Q_h=I[fh]\,1 .
\]

The further input is the ordinary scalar force
\[
 \delta_H P_f=-Z_1(f)-U_1(f),\quad
 Z_j=I[v^j b^{ik}\partial_i\phi\,\partial_k f],\qquad
 U_j=I[v^j u'(\phi) f].
\]
The four metric positions commute with \(P_f\) and with this force. These premises concern the full operators, including any ordering effects. A modified force must be checked separately. The theorem needs neither a free scalar nor any sign restriction on the potential.

## A fixed generator acting at every frequency

Let \(Y_j\) replace \(b^{ik}\) by the coordinate identity in \(Z_j\). With \(f=\sin(nx^0)\), the needed metric responses are
\[
\begin{aligned}
 \delta_{K_L}(Z_1,U_1)&=(-Z_2/2,-3U_2/2),\\
 \delta_{K_V}(Z_2,U_2)&=(-Z_2,-3U_2/2),\\
 \delta_{K_T}Z_2&=-2Y_1,\quad
 \delta_{K_L}Y_1=-3Y_2/2,\quad
 \delta_{K_W}Y_2=3n^2 Q_f/2 .
\end{aligned}
\]
These are [calculated on the full metric](NormalRates.lean), including its off-diagonal entries. The last step integrates by parts. Put
\[
 S=\delta_{K_V}(\delta_{K_V}+3/2) C,\quad
 A=\tfrac43\delta_{K_W}\delta_{K_L}\delta_{K_T}S,\quad
 B=\delta_C A .
\]
Jacobi now gives \(\delta_C P_f=Z_2/3+U_2\), \(\delta_S P_f=-Z_2/6\), \(\delta_A Q_f=0\), \(\delta_A P_f=-n^2 Q_f\), hence
\[
                             \delta_B Q_f=n^2 Q_f .
\]
See [the operator calculation](NormalExtract.lean). The interaction dropped out because its volume weight differs from that of the gradient. The operator \(B\) is independent of \(f\).

Assume there is a finite \(s\ge0\) such that every vector \(x\) of the invariant domain has \(\|Q_{\sin(nx^0)}x\|\le C_x n^s\) for all \(n\ge1\). The exponent is common, the constants can vary. The [iteration and smooth smearing argument](NORMAL.md) with \(2P_f\) gives a contradiction for every unit vector. Thus the whole form vanishes. See [MatterDynamics.trivial](NormalMatterNoGo.lean). A representation with fields of unbounded distribution order across this domain is outside this result.

## Check on the actual Einstein–scalar waves

[NormalWaveShift](NormalWaveShift.lean) identifies \(\delta_H M_a\) with twice the first-order operator \(-i\partial_{X_a}\) determined by the symbol. The fields for \(L,Q_f\) have respectively metric component \(-vq/2\) and scalar component \(f/(2v)\). Their bracket gives \(3f/8\) in the scalar direction, with the convention in [NormalWaveMomentum](NormalWaveMomentum.lean). Thus \(P_f=-i\partial_{\phi}[f]\) exactly. The scalar translation commutes with the kinetic part. Differentiating the full potential gives the force above. [wave_dynamics](NormalWaveForce.lean) verifies all the algebraic premises for every interaction in the project and every cosmological constant. The symmetry and finite-order conditions are proposed Hilbert-space requirements.

A shorter argument on these particular waves removes the order assumption entirely. It also removes \(V,T,W\) and the force assumption. See [the local translation obstruction](NORMAL-LOCAL.md). The longer force calculation remains useful when a change of representation changes how translations act on the domain.
