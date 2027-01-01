# One observation of an unknown state at two unknown epochs

A preparation need not carry a known coherent waveform. Even the reference
vacuum contains enough information **after evolution** to estimate both
epochs and the signed expansion rate, in the limit described below. The
measurement examines more and more modes. Each run uses one state and a
single finite positive operator valued measure (POVM) on the neutral
Hilbert space.

## What is established

Use the [two-epoch model](TorusGravitonEndpoints.md) and the full
[clipped evolution](TorusClip.md) in its fixed torus chart. Put
\(H=-c/4\ne0,\ k=e^{-s}/H\), where \(e^s\) is the reference length.
For log-scale offsets \(x,t\) in the window, the measured vector is
\[
                U_h(t)U_h(x)^* y .
\]
The launch state \(y\) is expressed in a **common** representation for
all candidate launches. In particular, the same reference vacuum can be
prepared at different \(x\). Matching means that the tensor widths are
\(e^s\sqrt{\omega_i/2}\) in the normalization of `Matched`. The measurement
uses the mode labels and \(h\). Interpreting the output in geometric units
uses \(s\).

In `ADM.Quantum.Osgood.Pair.Survey`, [`universal_exists`](TorusGravitonSurveyUniversal.lean)
constructs a single sequence of apparatuses. Its table returns
\(\hat p=(\hat k,\hat x,\hat t)\) with \(\hat k\ne0\). Write \(p=(k,x,t)\),
\(\Delta=t-x\), and put hats on the corresponding estimates.

* [`Universal.durations`](TorusGravitonSurveyBlind.lean) recovers
  \(\Delta\) and the signed central proper duration \(e^s k\Delta=\Delta/H\)
  in probability, uniformly including \(t=x\).
* [`Universal.ordered`](TorusGravitonSurveyBlind.lean) recovers \(p\)
  in probability uniformly on every region \(|t-x|\ge\eta>0\).
  This includes \(x=0\). At \(t=x\), `travel_self` gives \(y\) exactly,
  for every rate and every such epoch. Separate recovery is impossible
  there from these data.
* [`Apparatus.geometry`](TorusGravitonSurveyGeometry.lean) gives the
  geometric readout on compact search sets away from the diagonal.
  The outputs are \(e^{s+x},e^{s+t},e^{-s}/k\) and
  \(\Lambda=3(e^{-s}/k)^2\), for the central Einstein solution.

Fix a valid chart, its window and the other width data. Given any
norm-compact family of unit vectors and positive error and failure
tolerances, there is an \(h_0>0\) such that the conclusions hold for
**all** vectors in the family, matched frames and allowed epochs
whenever \(0<h<h_0\). A singleton suffices for any fixed unknown pure
input. The apparatus needs no supplied search bound or particle cap.
The threshold can depend on the model and the family. There is no
uniformity claim over the whole unit sphere.


## Why the inversion works

The [exact transfer](TorusGravitonSurveyWave.md) of the initial data
\((1,i)\) defines a complex disk coordinate \(d(k\omega,x,t)\).
Let \(u=k(e^{-x}-e^{-t})\), \(Z=\exp(-2in^4u)\) and
\(m_b(z)=(z-b)/(1-bz)\). The [large frequency expansion](TorusGravitonSurveyProfile.md)
and [sampling estimate](TorusGravitonSurveySampling.md) give six leading
complex readings
\[
 g_j=m_{\tanh t}\big(\tanh x\ Z^{r_j}e^{-2i a_j u}\big),\qquad
 (r_j,a_j)\in\{(1,0),(1,1),(1,2),(1,\sqrt2),(1,2\sqrt2),(2,0)\}.
\]
Each of the twelve real components uses a [disjoint group](TorusGravitonSurveyCluster.md)
of \(n\) actual lattice sites near \(r_j n^4+a_j\). The inversion treats
\(Z\) as a free unit complex number. It need not converge.

For \(x\ne0,\ t\ne x\), at least one progression determines the
[image circle](TorusGravitonSurveyCircle.md), fixing \(t\). The doubled
carrier then fixes the sign of the launch offset and the two
incommensurate spacings fix the unwrapped lag. The [inverse theorem](TorusGravitonSurveyInverse.md)
classifies the remaining ambiguities. At \(x=0\), all six answers reduce
to \(-\tanh t\). The rate has disappeared at this order.

The thirteenth channel uses a separate set of opposite-momentum pairs
and measures a smaller correction. At **each trial point**, fit
\[
 J_m(p)=\frac1{|S_m|}\sum_{i\in S_m}\omega_i\,
                   \operatorname{Im}d(k\omega_i,x,t).
\]
On \(x=0\) the [bias bound](TorusGravitonSurveyBias.md) gives
\[
 (1-e^{-t})J_m(k,0,t)\longrightarrow
 \frac{1-e^t}{2k\cosh^2t}.
\]
This separates the still ambiguous rates whenever \(t\ne0\). Substituting
this limit at a general launch would be unjustified. The proof keeps the
finite correction, [restricts to pairs](TorusGravitonSurveySeparation.lean)
whose correction gap is at most \(2/\sqrt{m+1}\), then uses compactness
to choose the [primary tolerances](TorusGravitonSurveyFit.md). The
continuous target for this step is
\((\Delta,\Delta x,(1-e^\Delta)/(2k\cosh^2\Delta))\), which collapses
the unobservable diagonal.


## What the apparatus costs

At \(n=\lfloor(\log(1/h)/256)^{1/5}\rfloor\), the
[joint POVM](TorusGravitonSurveyMeter.md) has
\(((n+1)^{12}+1)^{13}\) possible raw records. The index \(m\le n\)
of the amplified channel grows sufficiently slowly that statistical
and dynamical errors fit the two tolerances. The [nonlinear error](TorusGravitonSurveyRapid.lean)
is first controlled on finite particle states. The bounded effects and
unitarity extend the conclusion by density and a finite norm cover.
The [last selection](TorusGravitonSurveyUniversal.lean) increases the
search box and tightens the maximum of
\[
 |\hat\Delta-\Delta|,\quad|\hat k\hat\Delta-k\Delta|,\quad
 |\Delta|\operatorname{dist}(\hat p,p).
\]
The schedules use existence and choice. This gives no practical sample
size, detector construction in matter, or computable \(h_0\).

The [fixed-detector limit](TorusGravitonSurveyQuiet.md) is a useful
control. All bounded classical tests continuous at zero yield the same
limiting value. For the stated self-adjoint detectors, buffered spectral
events and uniformly Lipschitz responses lose contrast as well. This
leaves room for the growing joint measurement. The result depends on a
specified canonical frame and preparation convention, an available
reference length for conversion, and a local reduced vacuum dynamics.
It establishes statistical access to relational intervals under those
assumptions. It does not select a preferred vacuum, a clock variable or a
global time orientation from the gravitational constraints alone.
