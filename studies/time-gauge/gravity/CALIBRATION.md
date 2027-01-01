# Can the same clock tell an unknown expansion rate from an unknown time?

**One nonzero triangle suffices if the coupling strength is calibrated.** A measured free rate controls a smooth pulse. Three free binary probabilities give the signed rate. The slopes of four interference probabilities in one three-quantum channel give the response to the pulse. Together these determine \(H\ne0\) and the output time \(t\) on either branch, with the convention \(a(0)=1\). There is a precise ambiguity if one also allows the pulse height to vary.

Import `TensorCubicProtocol` and open `ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale`. Use the [translation-fixed probes](DeSitterPhysical.md) and the [interference experiment](TENSOR-TIMING.md). All probabilities and derivatives here are exact ensemble quantities.

## What the data cannot distinguish

Let \(H_c=-c/4,\ a_c(r)=e^{H_cr},\ R_c=H_ca_c\). A `History s t f` is a smooth function zero near both endpoints of \(s<t\) and outside the interval. Silent padding before the experiment is allowed. The input is the prepared free vacuum. The data `Same` compare the free output rate and every first-order complex response coefficient. For any two such experiments on nonzero backgrounds `same_iff` proves equality of these data exactly when
\[
 \rho=H_c/H_d>0,\quad b=\log(\rho)/H_d,\quad \tau(r)=\rho r+b,\qquad
 v=\tau(t),\qquad p(\tau(r))=\rho f(r)\quad\text{for all }r.
\]
Here \(p\) is the second pulse and \(v\) is the second output time. Indeed \(a_d(\tau(r))=\rho a_c(r)\), so the free rate, basis and conformal phase agree. A change of variables transfers the transition integral to the first background with pulse \(p\circ\tau/\rho\). Injectivity of the full profile measurement forces equality, including outside the active interval. A common known peak \(\max|f|=\max|p|>0\) forces \(\rho=1\) (`calibrated`). The start time itself is not recovered.

## A single channel

1. From the free probabilities with settings \((1,1),(1,-1),(0,1)\) at site zero, compute \(R\) using `Torus.probeRate`. Take the reference \(d=-4\) for \(R>0\) and \(d=4\) for \(R<0\), so \(H_d=\pm1\). Fix a triangle \(g\) with \(V(g)\ne0\) once. `fundamental` uses the first \(3,4,5\) triangle with a nonzero polarization.
2. On the reference background fix \(n\ge2\) with
\[
 b_g=B_g[-1,1;d,\chi_n]\ne0,\qquad
 \chi_n(y)=\operatorname{smoothTransition}(2-n^2 y^2).
\]
`tone_pos` and `reference` prove existence. The source at zero is nonzero and continuous. After rotation it has positive real part throughout a sufficiently short pulse. The theorem does not specify a numerical \(n\). Only two reference choices are needed.
3. Use the control \(f(r)=\chi_n(\log(R_c(r)/H_d)/H_d)\). Its argument is the reference time \(\tau(r)\). It depends on a free rate throughout the run, with no externally supplied proper-time schedule. `Protocol.signal` verifies the control formula directly from the free probe. `Map.runs` gives a complete run.
4. At the output measure the complex response \(B\) in this one channel using the [four probability slopes](TENSOR-TIMING.md). The free output rate fixes the analyzing basis. For any complete run `Map.full` gives \(B=(c/d)b_g\). Hence
\[
 c=d\,\operatorname{Re}(B/b_g),\qquad
 t=\log(R_c(t)/H_c)/H_c .
\]
`fixed_triangle` quantifies over all \(c\ne0\). `Protocol.reads` applies to any preparation with the indicated first derivative in the tested coordinates. `Protocol.realizes` constructs normalized vectors with those derivatives.

The control assumes that independent free preparations supply rate information during the run and that the change in coupling is in known units. This is an ideal response experiment. It gives neither a single-copy feedback mechanism nor a reason why a gravitational self-interaction in isolation would be switchable. The time coordinate uses the homogeneous de Sitter normalization. Local proper time on the perturbed spacetime and full constraint-invariant dynamics remain open.

[One nonzero coupling](WickScale.md) replaces the slope limit by a fixed-strength experiment and proves a sampling bound for its final detector under exact triggering.
