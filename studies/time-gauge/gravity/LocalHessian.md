# What a finite local boundary Hessian can do

Use the flat unit torus metric and zero background scalar, with each coordinate periodic by \(2\pi\). All averages use the normalized torus measure. The theorems are in `ADM.Quantum.LocalHessian`. Import `LocalHessianChern` for all the results.

Let \(F\) be a real action on the project's smooth positive metric and scalar configurations. For example, it could be a proposed boundary log amplitude. The three hypotheses are independent inputs to the argument.

* `HasLocal F B` requires actual derivatives along every straight admissible line and \(\delta^2F(v,v)=\langle Bv,v\rangle\). Each component of \(Bv\) is a finite linear combination of coordinate derivatives of the input components with fixed smooth coefficients. The coefficients may vary in space. `local_integrated` proves this property for every existing integrated local label by induction on density expressions.
* `Scale F` means \(F(e^s q,\phi)=F(q,\phi)\) for every constant \(s\). Only global Weyl invariance is needed. `scale_of_zero` derives it from vanishing infinitesimal dilation for integrated labels.
* `Cover F` requires
  \[
  F(k^2 q(kx+b),\phi(kx+b))=k^3 F(q,\phi)
  \]
  for every positive integer \(k\) and translation \(b\). The \(k=1\) instance includes translations. For \(k>1\) these maps are many-to-one covers. Invariance under infinitesimal spatial shifts alone does not supply the cover hypothesis. `Natural.pullback_value` proves it for a weight-one density whose finite, realizable jets transform under local positive coordinate dilations. Each derivative contributes one power, a metric component two and a scalar zero. The proof constructs the configuration pullback and proves preservation of the normalized average on functions.

For a nonzero lattice direction \(p\), any phase \(r\) and fixed real component amplitudes \(A\), take \(v=A\sin(kp\cdot x+r)\) and its cosine partner. `trace_polynomial` proves the sum of their quadratic responses is a polynomial in \(k^2\). Adding the partners removes oscillatory terms before integration. Translation makes their responses equal. Scale and cover force each to be \(k^3\) times the unit-frequency response. An even polynomial agreeing with a cubic on all positive integers has zero cubic coefficient. Thus `standing_second` proves the actual second derivative vanishes.

For two fixed polarizations on one lattice ray, `plane_response` leaves an alternating response between cosine and sine amplitudes. For the project's plus and cross tensors on the first coordinate, `tensor_response` gives
\[
\delta^2F(h_k,h_k)=k^3(ad-bc)\,\delta^2F(h_1^+,h_1^+)
\]
where the plus profile is \(a\cos+b\sin\), the cross profile is \(c\cos+d\sin\), and \(h_1^+\) uses \(a=d=1,\ b=c=0\). `chern_natural` checks the metric two-jet law for the actual gravitational Chern–Simons density, and `sharp` exhibits the value \(2\) for that unit circular mode. Opposite circular polarizations cannot both have strictly negative quadratic response.

Consequently a nonzero parity-even cubic damping kernel on the standing tensors needs to depart from at least one of the three hypotheses. A nonlocal kernel can depart from finite differential order. The result neither selects such a kernel nor classifies actions globally. It concerns boundary data and gives no estimate on finite-volume corrections.
