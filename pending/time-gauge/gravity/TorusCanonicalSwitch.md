# A non-scalar clock on the same nonlinear vacuum history

Import `TorusCanonicalSwitch`. All results below are in `ADM.Quantum.Osgood.Quadratic.Canonical.Switch`.
Fix a nonlinear clipped atlas window with radius \(a>0\), width \(\rho\), and a matched frame. Let \(U_t\) denote the actual neutral propagator from launch to log-scale offset \(t\), \(\Omega\) its vacuum input, and \(D\) the associated group-averaged history dynamics. The same physical class \(z\) has \(x=D.\mathrm{read}(0)z\) and \(D.\mathrm{read}(t)z=U_t x\). The results concern changes of the evaluation map on this quotient. The nonlinear dynamics and the group average are retained.

## Selecting two readings can break normalization

For an orthogonal projection \(P\), put \(T=(1-P)+PU_t\). `splice_norm` and `splice_iff` give
\[
  \|Tx\|^2-\|x\|^2=\|PU_t x\|^2-\|Px\|^2.
\]
The map is isometric exactly when \(P\) commutes with \(U_t\). For \(P=|p\rangle\langle p|\), \(b=U_t^\ast p\), \(f=\langle b,p\rangle\), the rank-one formula gives
\[
  Tx=x+p\langle b-p,x\rangle,\qquad Tp=fp,\qquad
  T^{-1}=1-f^{-1}(T-1)\quad(f\ne 0).
\]
At zero overlap the data lose the entire line through \(p\). Any left inverse has norm at least \(1/|f|\).

All small-\(h\) statements below are uniform over matched frames and over the specified offsets. On each slab \(0<\delta\le |t|\le a\), `weak_pair` and `weak_compact` derive vanishing matrix elements from the physical time meter. In particular:

* For **any fixed finite-rank** projection the splice tends uniformly to zero on unit inputs in its range (`fixed`). A rank-one calibration with a positive overlap floor must leave every fixed norm-compact set (`escapes`).
* For \(p=U_t\Omega\), the late probability on \(\Omega\) is 1. The raw squared norm tends to 2, its naive renormalized late weight tends to \(1/2\), and \(\|Tp\|\to0\). This is a near singularity. Exact orthogonality at finite \(h\) is unnecessary.
* The **same evolution at the same offset** permits a stable raw chart. One of the two normalized rays \(4U_t\Omega+\zeta\Omega\), \(\zeta\in\{1,i\}\), has \(|f|\ge1/10\) and \(\|T\Omega\|^2\ge3/2\). Combining the two overlaps cancels the unknown matrix element involving \(U_t^2\). Here \(\|T^{-1}\|\le21\) and naive renormalization underestimates the true late probability by at least \(1/6\) (`alternatives`, `Calibrated.cost`, `Calibrated.bias`). That same projection works on a neighborhood of the chosen offset with inverse norm at most 41 (`stable`). No common neighborhood size in \(h\) is asserted.

## Two distinct repairs

**Retain both rows.** In the transverse chart the two vector equalities `dual_rows` hold exactly on all histories. Give its coordinates the positive metric \(G=(T^{-1})^\ast T^{-1}\), and transport each effect or operation \(A\) to \(TAT^{-1}\). `dual_born`, `Chart.matrix` and `Chart.change_comp` give the old matrix elements, products, and associative changes of coordinates. The calibrated metric satisfies \(\|y\|^2/9\le\langle y,Gy\rangle\) and \(\|G\|\le441\). The raw rows do **not** in general form an orthogonal measurement in this metric. For input \(b\) the raw late component has metric length squared \(|f|^{-2}\). The proper transported late projector is \(T|b\rangle\langle b|T^{-1}\) (`Chart.late_length`, `Chart.proper_late`).

**Retain the late row and use an ordinary unitary evaluation.** Return to \(p_t=U_t\Omega\). `pivot` selects a neutral pure shear occupation \(q\) with particle count growing at least as \(1/h\), orthogonal to \(\Omega\), and with \(|\langle p_t,q\rangle|\le1/2\) simultaneously over the whole compact interval. This uses compactness of the actual orbit for each \(h\). With
\[
   W(b,p)=1-\frac{|b-p\rangle\langle b-p|}{1-\langle p,b\rangle},
   \qquad V_t=W(q,p_t)\,W(\Omega,q),
\]
`clock` is strongly continuous through \(V_0=1\), \(V_t\Omega=p_t\), and \(P_t V_t=P_t U_t\). It **changes the early row**. Every unitary keeping this late row must annihilate the complementary component on \(\Omega\), whose raw squared norm tends to 1. Away from launch every fixed vector orthogonal to \(\Omega\) is asymptotically unchanged (`completion_early`, `loss`, `profile`).

## One physical state distinguishes the switch from every scalar evaluation

The switched evaluation is \(V_t D.\mathrm{read}(0)\). It preserves the group-averaged inner product and the quotient under joint translations. Changes \(V_t V_r^\ast\) compose exactly. With the **same detector in each set of coordinates**, the actual high-frequency clock \(K_h\) satisfies
\[
 V_t^\ast K_h V_t x \longrightarrow -\tanh(t)\,|\Omega\rangle\langle\Omega| x
\]
for every fixed unit input, uniformly for \(|t|\le a\), including moving offsets near zero. The key extra control is that the meter commutes with the shear matrix unit creating the pivot, so \(\|K_h q\|\le\|K_h\Omega\|\). `transfer` bounds the residual by
\(3\|K_h x\|+17\|K_h\Omega\|+5\|(K_h+\tanh t)p_t\|\).
Hence the binary yes probability converges to
\((1-\tanh(t)|\langle\Omega,x\rangle|^2)/2\) (`meter_limit`, `switched_signal`).

The binary test on the vacuum and one neutral shear excitation already excludes a common scalar reindexing (`distinct`). For a **single** history take their normalized equal superposition. Use the three-outcome binomial meter of degree two. The expected score \((u-y)^2+u^2-1\) of its raw output \(u\in\{-1,0,1\}\) equals \(\|(K_h-y)x\|^2\) on a unit vector. At any ordinary evaluation \(r\), putting \(y=-\tanh r\) makes this small. The switched limiting vector has squared residual at least \(\tanh^2(t)/4\) against every scalar. `single_history` proves the \(\ell^1\) distance of the two three-outcome laws on the same quotient class is at least
\[
 \left(\frac{\delta}{8\cosh^2 a}\right)^2
\]
for all sufficiently small \(h\), **simultaneously** for \(\delta\le |t|\le a\) and \(|r|\le a\). The scalar alternative may depend on \(h\), frame and offset. This distinguishes laws, without a claim of certain discrimination in one shot. The statistic uses only these first two moments and supplies no witness of coherence between the branches.

## Transporting the same experiment

Holding the test formula fixed compares different physical questions. To retain the **same** physical effects and state changes from the ordinary slice, conjugate each by \(V_t U_t^\ast\). `carried_kicks`, `record_state`, `record_born` and `record_physical` prove exact transport of the two ordered nonlinear interventions, their adaptive choice after a clock tape, and the entire joint law on every class. The transported tape gives the same unnormalized conditional vector in the changed coordinates. `precise` transfers the existing contrast theorem with its original hypotheses, display resolution and success bounds unchanged.

The selector and the unitary completion use calibrated global gravitational projectors and the known vacuum orbit. The pivot is an auxiliary direction in the same neutral space. The construction supplies no local implementation, uniform energy bound for changing clocks, or uniqueness of the completion. The display tests are finite POVMs for each \(h\). The offsets of the causal protocol remain programmed. This is a non-scalar choice of evaluation in the clipped reduced theory, with no additional claim of a new constraint, a preferred clock or independence of all gauge choices.
