# The density derivative for a prescribed canonical momentum

The recovered material density in [MovingGauge](MovingGauge.md) is allowed to move. Nevertheless, for this law the ADM metric velocity of a smooth canonical momentum fails a first-order test at every point where the lapse times the momentum is nonzero. This includes pure traceless momentum. The kinetic velocity uses the normalization of [HorizontalGaugeKinetic](HorizontalGaugeKinetic.md).

## 1. What is being tested

Let \(q\) be a typical rough metric as in [HorizontalGaugeTail](HorizontalGaugeTail.md), and \(N,\pi\) any spatially smooth lapse and symmetric contravariant momentum density. These fields may be chosen separately for each sample. Take a family
\[
 q_\tau(x)=\Phi_\tau(x,q(x)),\qquad
 \Phi_0(x,Q)=Q,\qquad
 \partial_\tau\Phi_\tau(x,Q)|_0=
 \frac{N(x)}{\sqrt{\det Q}}\Big(Q\pi(x)Q-\frac12\operatorname{tr}(Q\pi(x))Q\Big).       \tag{1}
\]
Here \(\Phi_\tau\) is a smooth pointwise matrix map near the compact launch graph, with continuous mixed time and matrix derivatives. In (1) the rate is prescribed *as a function of the input matrix*, with \(N,\pi\) held fixed in that differentiation. It is enough that the induced leading coefficient matrices have the mixed derivatives below. Merely giving the pointwise value of \(\dot q_0\) on a single path does not imply this hypothesis.

This class includes the linear step obtained by adding \(\tau\) times the right side of (1), which stays positive for sufficiently small \(\tau\) by compactness. It also includes the exact local ordinary differential equation with any prescribed spatially smooth \(\pi_\tau,N_\tau\) continuous in time in the smooth topology, by smooth dependence on initial matrices on compact positive ranges. The lapse may change sign. A smooth material transport can be removed by its inverse, using the coordinate-change argument in section 3 of HorizontalGaugeTail. The argument does not assume uniform regularity across the sample space.

## 2. Three measured powers

Fix \(x\) and put \(q=RR^\top\) as in the tail calculation. Write \(v=\sqrt{\det q}\), \(l=N/v\), \(C=R^\top\pi R\), and \(T=\operatorname{tr} C\). For a nonzero constant direction \(a\), put \(w=R^\top a\), \(P=ww^\top/(w^\top w)\), \(p=\operatorname{tr}(CP)\). We use the two scalar readings
\[
 y_\tau=\log\sqrt{\det q_\tau},\qquad f_\tau=\log(q_\tau(a,a)).
\]
Their velocities at zero are \(-lT/4\) and \(l(p-T/2)\).

Perturb the input matrix as \(Q_s=R(I+2sX)R^\top\), \(X=X^\top\). Let \(Y_\tau,D_\tau\) be the symmetric matrices representing the \(s\)-derivatives of the two readings on this perturbation by trace pairing with \(X\). Thus \(Y_0=I,\ D_0=2P\). The factor of two is fixed by the metric variation \(R(X+X^\top)R^\top\) induced by frame noise. The difference chain rule and equation (1) of HorizontalGaugeTail give the three fine-scale powers of \(y_\tau,f_\tau\) and their mixed product as
\[
 \frac{C_{\rm prof}(Dh(x)u)}3\,
 \big(\operatorname{tr}Y_\tau^2,\ \operatorname{tr}D_\tau^2,\
                   \operatorname{tr}(Y_\tau D_\tau)\big).                          \tag{2}
\]
Here \(C_{\rm prof}\) is the original positive angular profile, and \(u\ne0\) the difference direction. Explicit \(x\) dependence of the smooth map contributes only lower-order errors to these differences. The mixed product follows by polarizing the sum. At every output having the typical metric relations, the three powers must be in ratio \(3:4:2\), independently of how its material coordinates changed. Thus
\[
 3\operatorname{tr}D_\tau^2=4\operatorname{tr}Y_\tau^2,\qquad
 3\operatorname{tr}(Y_\tau D_\tau)=2\operatorname{tr}Y_\tau^2.                       \tag{3}
\]

## 3. The first variation after taking the limit

For \(M_s=I+2sX\), replace \(l,T,p\) in the velocities by
\[
 l_s=l/\sqrt{\det M_s},\qquad T_s=\operatorname{tr}(M_s C),\qquad
 p_s=\frac{\operatorname{tr}(M_s C M_s P)}{\operatorname{tr}(M_s P)}.
\]
Differentiating in \(s\) and using the mixed derivative gives
\[
 \dot Y=l(TI-2C)/4,\qquad
 \dot D=l\big(2(CP+PC)-2pP-C-(p-T/2)I\big).
\]
Consequently
\[
 (\operatorname{tr}Y^2)'=lT/2,\qquad
 (\operatorname{tr}D^2)'=2lT,\qquad
 (\operatorname{tr}YD)'=l(T-2p).                                                   \tag{4}
\]
In particular, the original density estimator applied to \(q_\tau\) gives
\[
 L_\tau=L\big(\operatorname{tr}Y_\tau^2/3\big)^{3/(2r+1)},\qquad
 \dot L=L\,\frac{lT}{2(2r+1)},\qquad L=|\det Dh|.
\]
For a nonzero trace of fixed lapse-weighted sign this already violates total mass preservation. More generally, (3) would force *equal* relative growth rates \(lT/6=lT/2\) for both powers, so \(lT=0\). The mixed equation then forces \(lp=0\) for every direction. Polarization gives \(lC=0\), or equivalently **\(N\pi=0\)**.

The proof only needs (3) along a sequence of nonzero times tending to zero. No interchange of differentiation and high-frequency averaging is involved. Choose one conull Borel set on which the ratios hold for rational directions and almost all points and difference directions, and on which the input chain rules apply. For any such input and a sequence of such outputs, intersect these countably many full-measure spatial sets. Extend the equations at each time to all directions by continuity, since \(R\) is invertible. Equation (4) then gives \(N\pi=0\) almost everywhere and hence everywhere by continuity. In particular a prescribed nonzero \(N\pi\) takes each typical sample outside the chosen conull set for every sufficiently small nonzero time, with a possibly sample-dependent threshold. A measurable flow with all sufficiently close marginals absolutely continuous cannot have nonzero \(N\pi\) on a set of positive probability. If \(N\pi\ne0\) almost surely and the maps are defined at common times, the probability outside that conull set tends to one by bounded convergence.

For comparison the bounded insertion \(A=\int F/(1+F)\), \(F=q_{ii}\), has *matrix-dependent* momentum \(a'(F)e_i e_i^\top\), \(a(F)=F/(1+F)\), at unit lapse. Directly differentiating \(-Fa'(F)/(4v)\) along \(Q_s=(1+2s)q\) gives \(\operatorname{tr}\dot Y=F(a'-2Fa'')/(4v)\). The relative rate of the recovered density is
\[
       \frac{F(1+5F)}{2(2r+1)v(1+F)^3}>0 .
\]
Even just this statistic would fail for a classical transport by that velocity. The polynomial argument in HorizontalGaugeKinetic also rules out its weak form without assuming a flow.

## 4. Scope of the proof

In `ADM.MovingGauge.Horizontal.Canonical`, [Rays](HorizontalGaugeRays.lean) checks the determinant, trace and ratio derivatives. [Canonical](HorizontalGaugeCanonical.lean) checks the two velocity differentials, the mixed-derivative implication `Tangent.rate` and the final `forced_zero`. [Momentum](HorizontalGaugeMomentum.lean) checks all three power rates and the density rate. [Mismatch](HorizontalGaugeMismatch.lean) proves incompatibility on a sequence and polarization, including the case of traceless \(C\).

Equation (2) and the sample-space implications are written analytic arguments using the chart law. A genuine Einstein evolution with a rough curvature force in \(\dot\pi\) may fail the mixed-derivative assumption. The geometric result alone does not address that evolution. The separate one-Hamiltonian form test addresses any proposed quantum evolution satisfying its specific position-domain requirements.
