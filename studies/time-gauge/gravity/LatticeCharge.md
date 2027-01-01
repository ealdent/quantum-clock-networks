# The residual translation test for real tensor modes

A finite TT perturbation can solve every **linearized** ADM spatial constraint and still fail to be tangent to any family solving the exact constraints. At the homogeneous torus the three constant shifts give a quadratic test. One traveling mode fails. Two traveling modes of opposite angular charges can pass even though neither passes separately.

For the vacuum at nonzero expansion, [LatticeExact](LatticeExact.md) proves the converse with all nonlinear constraints imposed pointwise. [LatticeLift](LatticeLift.md) gives the order-by-order construction.

The Lean namespace is `ADM.Quantum.LatticeCharge`. The main statements are `Extension.metric_necessary`, `Extension.quadratic`, `Extension.linear`, `Extension.residual` and `sharp`.

## Normalization and sign

Follow the [real tensor modes](LatticeTT.md) and [shifted ADM symbol](HJ-TENSOR-SYMBOL.md). For a finite set \(S\) of sites \(i=(k,\lambda)\), take one forward representative \(k\in\mathbb Z^3\setminus\{0\}\) for each antipodal pair and either polarization \(\lambda\). Each site includes both quadratures. `idx i 0` is sine and `idx i 1` cosine, exactly the two slots of `TensorForm.Index`. Amplitudes outside \(S\) are ignored. `synth` forms the real sum \(F_S(x)\) from the orthonormal smooth tensor fields.

For \(X=e_j\), `axis_lie` identifies the actual spatial Lie derivative of the metric and scalar with componentwise \(\partial_j\). Its coordinate action is \((x_s,x_c)\mapsto k_j(-x_c,x_s)\). The project's ADM generator uses the plus sign \(D_X=\langle\Pi,\mathcal L_X z\rangle\), as checked against `Metric.D` in `spatial_eq`. Thus `synth_charge` and `scaled_charge` give
\[
 Q_j(x,p)=\langle e^{-s}F_S(p),\partial_j(e^s F_S(x))\rangle
 =\sum_{(k,\lambda)\in S} k_j\big(x_{k\lambda,s}p_{k\lambda,c}-x_{k\lambda,c}p_{k\lambda,s}\big).
\]
Here \(s\) in the exponential is the metric log scale. The subscript \(s\) in the sum denotes sine. The paired basis already accounts for both off-diagonal metric entries and the mean square of a sine. No extra factor of two occurs.

## Why second-order corrections cannot repair a nonzero charge

Use a perturbation parameter \(t\), independent of physical or volume time. Let \(z_0=(e^s\delta,0)\), \(V\) be the integrated volume and set \(\Pi_0=c\,dV(z_0)\). The homogeneous Hamiltonian branch has \(c^2=16\Lambda/3\). The spatial proof applies to any real \(s,c\), since \(dV(z)\) annihilates every spatial Lie derivative exactly. `Extension` specifies the first derivatives
\[
 \dot z_0=e^sF_S(x)=v,\qquad
 \dot\Pi_0=c\,V''(z_0)v+e^{-s}F_S(p).
\]
In particular the momentum derivative includes the variation of the volume covector. The scalar can enter the path at higher orders. Each field component must be jointly smooth in \(t\) and space on some interval about zero, with the indicated pointwise derivative. `SmoothSlice.jets` derives the needed spatial jet variations. There are no assumptions on the second derivatives of the path.

`Extension.linear` gives \(D_X'(0)=0\) for **every** smooth shift. For a constant shift both \(\Pi_t-c\,dV(z_t)\) and \(\partial_j z_t\) vanish at zero. `product_limit` proves their integrated product limit via continuous filled secants. `Extension.quadratic` then gives
\[
 \lim_{t\to0,\ t\ne0} \frac{D_{e_j}(z_t,\Pi_t)}{t^2} = Q_j(x,p).
\]
For \(Q_j\ne0\), `Extension.residual` gives \(|D_{e_j}|>|Q_j|t^2/2\) at every sufficiently small nonzero \(t\). Even a sequence of exact solutions on this smooth path approaching zero is impossible. `Extension.metric_necessary` applies directly to the existing ADM constraint with a symmetric metric momentum and the given scalar field.

`affine_extension`, `affine_symmetric` and `affine_exact` construct genuine smooth representatives, affine near zero in both original coordinates and original momenta, with \(D_{e_j}=t^2Q_j\) exactly. Consequently `sharp` characterizes smooth extendibility for **the three constant shifts alone**. This converse says nothing about arbitrary spatially varying shifts, Hamiltonian constraints, higher-order gravitational evolution or other possible stability tests.

## Examples, dynamics and translations

* `standing_charge` gives zero whenever \(p=a x\). `travelling_charge` gives \(Q=k\) for a single sine coordinate and cosine momentum of unit amplitude. `travelling_obstructed` excludes a smooth completion that obeys even the constant-shift tests.
* `balanced` and `balanced_nonzero` use both polarizations at the same \(k\), with both sine coordinates equal to one and cosine momenta \(+1,-1\). These are nonzero fields with cancelling contributions. `balanced_line` gives an exact path for the three translation tests.
* `canonical` allows a separate real determinant-one two-by-two transformation of \((x,p)\) at each site, common to the two quadratures. `conserved`, `comoving` and `scaled_conserved` apply to the actual `HJ.Flow.DeSitter.Mode` equations and the comoving variables using the conserved Wronskian.
* `generator` differentiates \(Q_j\) against arbitrary coordinate and momentum variations and yields the canonical form paired with \((\partial_jF_S(x),\partial_jF_S(p))\). `synth_translated` and `velocity` identify the integrated action as literal pullback by \(y\mapsto y+u\). The coefficient rotation is \((q,r)\mapsto(q\cos\theta-r\sin\theta,q\sin\theta+r\cos\theta)\), \(\theta=k\cdot u\). `weyl_rotation` checks this against the paired displacement convention of `DeSitterPhysicalShift`. `invariant` gives charge invariance. This check uses the Weyl action on labels and asserts no new operator-domain theorem for unbounded quantum generators.

For replay, import `LatticeChargeAffine`, `LatticeChargeExamples`, `LatticeChargeDynamics` and `LatticeChargeTranslation`. Only the last requires `DeSitterPhysicalShift`. All tests involve finite TT superpositions.
