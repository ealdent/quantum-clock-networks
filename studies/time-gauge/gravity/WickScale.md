# A calibrated one-triangle clock at finite coupling

`WickScaleClock` imports the full proof chain. Most declarations are in
`ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale`. The protocol uses
the translation-fixed Hilbert space and the unitary group of the
parity-selected self-adjoint **integrated** cubic. Its group parameter
is an interaction strength. The time reported is the model's proper time
relative to the slice of unit scale factor.

## What is measured

Write \(H=-c/4\), \(R_c(t)=H e^{Ht}\). The vacuum on its own reveals
\(R_c(t)\), leaving a scale ambiguity. Two free binary probes suffice.
The difference of the logarithms of their positive contrasts multiplied
by \(k^3\) is \(R_c(t)^3\). The signed real cube root determines the
branch \(d=-4\) for positive rate and \(d=4\) otherwise.

For the existing nonzero Einstein triangle `family 0`, a smooth real
reference pulse on each branch is chosen with nonzero complex slope
\(z_d\). The actual control is evaluated from the free rate throughout
the window via `Protocol.control_pair`. For every supplied upper bound
\(0<|H|\le M\), one positive coupling works on both branches.

* **Arbitrary complete run.** `finite_triangle` and `Protocol.finite_read`
  recover \((c,t)\) from three ideal output probabilities. The two free
  probabilities set the basis for one binary interference effect on the
  pulse ensemble. The decoder uses only the specified protocol, the bound
  and those three numbers.
* **Predetermined rate triggers.** `Protocol.triggered_run` starts and
  stops at \(R_d(-1)\) and \(R_d(1)\). For each sign the final basis is
  fixed in advance. The two reference vacuum probabilities are known.
  `Protocol.trigger_read` therefore requires just one unknown binary
  probability after the exactly triggered run.
* **Finite repetitions.** `Protocol.triggered_shots` controls the absolute
  error in \(H\) uniformly over both signs. Given also \(m\le |H|\) with
  \(m>0\), `Protocol.clock_shots` bounds the probability that either the
  Hubble error or the time error exceeds any prescribed tolerance. Shot and
  iteration counts can be chosen before learning \(c\).

## Why the scaling law holds for this extension

For a symmetric graph \(A\) and anticommuting unitary involution \(P\),
`ParityCayley.Data.graph_split` characterizes the selected extension by
\[
 (x+Px,y-Py)\in\overline{\mathcal G(A)},\qquad
 \langle b,x\rangle=\langle a,y\rangle
 \quad ((a,b)\in\mathcal G(A)).
\]
The conditions survive unitary frame change and real nonzero vertical
scaling of the graph. `ParityCayley.Identifies.lifted` and `.evolve`
transport the extension and its entire group. This step is essential
even when the original operator's powers agree on all core vectors.

Take the affine time map \(L\) with slope \(\rho=c/d=|H|\) matching the
free rates. Each of the three signed mode factors contributes \(\rho\).
The scale factor and time Jacobian remove two powers. Hence all eight
channels of the control \(p\circ L\) have integrated matrix \(\rho B_d\).
`closed_scale` and `observe_scale` transport the matrix argument to the
physical occupation space. For every complete window the measured
coherence is exactly \(F_d(\rho\alpha)\), by `Protocol.calibrated_observe`.
Dividing the control amplitude by \(\rho\) cancels the remaining scale.
`Map.flow_pull` and `Map.preparation_pull` then give identical matched
unitaries and states at every coupling. An absolute pulse calibration
is a genuine input.

## Explicit coupling, detector and accuracy

Let \(A_d\) generate the reference pulse and let \(\Omega\) be its
vacuum input. Define
\[
 E_d=2(\|A_d\Omega\|^2+\|A_d^2\Omega\|),\quad
 r_d=\frac{|z_d|}{2(1+E_d)},\quad
 r=\min(r_{-4},r_4),\qquad \alpha=\frac{r}{1+|M|}.
\]
These quantities depend only on the two references and the bound.
The two-point unitary increment estimate `responseAt_remainder` yields
\[
 |F_d(a)-F_d(b)-(a-b)z_d|\le |a-b| r_d E_d
 \qquad (|a|,|b|\le r_d).
\]
Consequently \(G_d=\operatorname{Re}(F_d/z_d)\) has every secant
slope between \(1/2\) and \(3/2\). This argument uses two graph powers
and the exact group law, with no convergence assumption on a Taylor series.

For orthogonal normalized vacuum and triangle directions \(p,q\), let
\(P_\pm\) project onto \(p\pm (z_d/|z_d|)q\). The single binary
effect \((I+P_+-P_-)/2\) is a fair mixture of \(P_+\) and the
complement of \(P_-\). If its click probability is \(b\), the scalar
input for inversion is \((b-1/2)/|z_d|\). Starting at zero, add this
input minus \(G_d(x)\) and clip to \([-r,r]\) each step. With a click
probability error at most \(u\), `Protocol.trigger_accuracy` gives
\[
 |\widehat H_n-H|\le \frac{2^{-n}r+2u/|z_d|}{\alpha}.
\]
For \(N\) Bernoulli trials with the specified marginal and pairwise
factorization, the chance of exceeding this bound is at most
\(1/(4Nu^2)\) for \(u>0\). The explicit product Born law is
`shots`, with its normalization and independence checked by `shot_law`.
Proper time comes from \(\log(R/H)/H\). The extra lower bound on
\(|H|\) enters only for uniform time accuracy.

## Limits

The sample count covers the final interference test. The control and
stop conditions still assume exact access to the free rate. No error
model for a noisy feedback loop, basis preparation, or reference
calibration is supplied. The reference pulse choice is existential,
and the bounds need the known reference responses. No numerical
calibration or practical resource estimate follows. The proof concerns
the specified self-adjoint realization of one integrated pulse. It
does not establish essential self-adjointness, time-ordered interacting
Einstein dynamics, or emergence of this clock in an unreduced theory.
