# Joint calibration of elapsed time and signed rate

Import `TorusGravitonDecode` and use the namespace
`ADM.Quantum.Osgood.Pair.Decode`. A parameter \(p=(t,d)\) consists of elapsed
log scale \(t\) and signed rate \(d=H e^s\), with launch log scale \(s\)
known. One decoder works for every continuous real report on the compact
parameter set \(K\) that takes a common value at all points with \(t=0\).

## What the decoder uses

The ideal and observed points in the signal plane are
\[
 I(t,d)=\left(-\tanh t,\ \underbrace{\frac{d(1-e^t)}{2\cosh^2t}}_{W(t,d)}\right),
 \qquad
 O_T(y,z)=\left(y,\ (1-e^{-\hat t})z\right),\qquad
 \hat t = \operatorname{Sample.decode}(T,y).
\]
`read K T y z` selects one \(q\in K\) minimizing
\(\|I(q)-O_T(y,z)\|_\infty\). The choice is fixed even when several
minimizers exist. Its inputs exclude the target report, tolerance, unknown
parameter, band center and error bound. For nonempty compact \(K\),
`read_spec` proves membership and minimality. The total definition returns
\((0,0)\) for empty or noncompact sets. The choice is noncomputable.

`ideal_eq_iff` characterizes ambiguity exactly. Equal ideal points force
equal times by strict monotonicity of the clock. For nonzero time, the
coefficient of \(d\) in \(W\) is nonzero, so the rates agree too. Every
launch point has ideal signal \((0,0)\). With exact raw data and
\(|t|\le T\), `read_exact` recovers \(p\) away from launch and returns a
launch point at launch.

## Uniform guarantee

Assume \(K\) is compact and \(|t|\le T\) throughout \(K\). Let \(F\) be
continuous on \(K\) and constant on its launch points. For every finite
bound \(B\) and every \(\varepsilon>0\), `calibrate` gives one
\(\eta>0\) valid for all \(p=(t,d)\in K\) and all \(y,z,z_0\) satisfying
\[
 |z_0|\le B,\qquad |(1-e^{-t})z_0-W(p)|<\eta,\qquad
 |y+\tanh t|<\eta,\qquad |z-z_0|<\eta .
\]
Then \(|F(\operatorname{read}(K,T,y,z))-F(p)|<\varepsilon\).
The center \(z_0\) can depend on the model, parameter and band.
The guarantee requires no division by the vanishing factor \(1-e^{-t}\).

1. `observed_close` combines the clock error estimate
   \(|\hat t-t|\le\cosh^2(T)|y+\tanh t|\) with uniform control of the
   continuous function \((u,v)\mapsto(1-e^{-u})v\) near the compact
   rectangle \([-T,T]\times[-B,B]\). Only the center \((t,z_0)\) must
   lie in this rectangle.
2. `read_bound` gives
   \(\|I(q)-I(p)\|_\infty\le 2\|O_T(y,z)-I(p)\|_\infty\)
   by minimality and the triangle inequality.
3. `calibrate_on` applies compactness to pairs in \(K\times L\), where
   \(L\subseteq K\) is a compact set of possible true parameters. The
   continuous report difference vanishes whenever the ideal points agree.
   This gives a uniform report bound for sufficiently close ideal points.
   Taking \(L=K\) yields `calibrate`.

## Reports and the launch obstruction

- `elapsed` estimates \(t\) by the first coordinate of \(q\).
- `duration` estimates the proper signed duration \(e^s t/d=t/H\)
  by \(e^s q_1/q_2\), assuming \(d\ne0\) throughout \(K\). At launch the
  duration vanishes for every such rate.
- `rate` estimates \(d\) by \(q_2\) uniformly for \(|t|\ge b>0\).
  Only the true parameter is restricted to this subset. The decoder
  searches all of \(K\), including any launch points.

A statistical converse requires a common outcome law at launch. For any
finite alphabet, any such law, and any real-valued decision rule,
`same_law_bound` shows that the two probabilities of error at least
\(\varepsilon\) sum to at least one when the targets differ by at least
\(2\varepsilon\). Each outcome must miss at least one open accuracy
interval. Thus `launch_constant` forces the launch values of \(F\) to agree
if some experiment achieves failure strictly below one half at every
launch point for each positive tolerance. The experiment and its alphabet
may vary with tolerance. Establishing a common launch law or the required
raw measurement accuracy for a specific physical model is separate work.
