# Quantum volume and one gravitational wave

A positive state space, a measurement and a calibrated clock can be
constructed for one **second-order** constraint on volume and tensor
amplitude. Neither variable has been replaced by a prescribed trajectory.
The clock reads volume relative to a reference slice. It still needs a
state preparation and a choice of measurement.

## From the gravitational symbol

Start from the [fixed-volume tensor chart](HJ-MINI.md). Retain its
quadratic **unit-lapse** constraint. Multiply the action by \(M>0\)
and set \(V=e^{3\alpha}\), \(x=\sqrt M\,u\). In terms of the old
momenta \(P_\alpha=3VP/M\), \(p_u=p/\sqrt M\), the new canonical form
is \(P\,dV+p\,dx\). For \(c^2=16\Lambda/3\), multiply the new constraint
by \(8M/(3V)\). [VolumeSymbol](VolumeSymbol.lean) gives

\[
 -P^2+\frac{v^2}{V^2}p^2+\kappa^2+q V^{-2/3} x^2=0,\quad
 v^2=\frac{8M}{3},\quad \kappa=Mc,\quad q=\frac{2Mk^2}{3}.
\]

Here \(q\) is a coupling and \(k\) a positive integer mode number.
Choose flat ordering in \(V,x\) after that rescaling. This ordering,
the mode truncation and the multiplication before quantization are
physical choices. The result is **not** a subspace theorem for the
full normal constraints. In particular there is no estimate of leakage
into the omitted modes or dynamical invariance under an arbitrary lapse.

## Global equation and state selection

On \(V>0,\ x\in\mathbb R\) we solve

\[
 \Psi_{VV}-\frac{v^2}{V^2}\Psi_{xx}
 +(\kappa^2+q V^{-2/3}x^2)\Psi=0,\qquad
 \Psi(1,x)=g(x),\quad \Psi_V(1,x)=i\kappa g(x).
\]

The derivative condition selects a linear sector **only at the initial
slice**. It is not a spectral positive-frequency condition for the
time-dependent shape operator. [VolumePull](VolumePull.lean) and
[VolumeOperator](VolumeOperator.lean) prove that
\(\Psi(V,x)=\sqrt V\, f(\log V,x)\) converts the equation, in both
directions, to
\[
 f_{ss}=v^2 f_{xx}-U(s,x)f,\qquad
 U=\kappa^2 e^{2s}+qe^{4s/3}x^2-\tfrac14,\qquad
 f_s(0,x)=(i\kappa-\tfrac12)g(x).
\]

[VolumeCauchy](VolumeCauchy.lean) gives existence and uniqueness on
the entire positive half-line for any \(C^2\) initial position and
\(v\ne0\). [ConeUnique](ConeUnique.lean) treats independent \(C^2,C^1\)
data and any real \(C^1\) potential on the log-volume plane. There is
no box, spectral cutoff, decay assumption or uniform bound on \(U\).
In characteristics \(\xi=x+vs,\eta=x-vs\), the integral equation on
each finite triangle is iterated with a factorial bound. The
[derivative identities](ConeDeriv-notes.md) prove classical regularity.
Recovering the integral equation from an arbitrary classical solution
proves uniqueness. The construction gives no extension across \(V=0\).

For compact initial data and \(\kappa\ne0\) the
[conserved charge](Cone-current.md) gives a genuine positive inner product

\[
 \langle f,h\rangle_{\rm phys}=
 \frac{\int (\bar f h_s-\bar f_s h)\,dx}{2i\kappa}
 =\int \overline{f(0,x)}h(0,x)\,dx .
\]

[The completion](ConeHilbert-notes.md) identifies the physical Hilbert
space with \(L^2(dx)\) by initial trace. This is integrated positivity,
without a claim of pointwise positive charge density. The Cauchy problem
and a compact-packet discrimination result also make sense at
\(\kappa=0\), where this charge normalization fails.

## One measurement of both variables

Let \(T_s\) take an initial vector to its \(f\)-position at log volume
\(s\). For \(q\ge0\), [VolumeObserve](VolumeObserve.lean) verifies the
hypotheses of [the norm bound](ConeObservation.lean). The operator is
strongly continuous, and injective on the whole completion for
\(\kappa\ne0\). A bounded inverse or a unitary \(T_s\) is not needed.
Set

\[
 C(s)=(1+2|i\kappa-\tfrac12|^2)e^{3|s|},\qquad B_s=C(s)^{-1/2}T_s .
\]

For any chosen probability measure \(\nu\) on log volume there is a single
contraction \(J:L^2(dx)\to L^2(d\nu\,dx)\). On smooth compact histories
it has representative \(C(s)^{-1/2} f(s,x)\). [VolumeJoint](VolumeJoint.lean)
constructs the extension. [VolumeJointLaw](VolumeJointLaw.lean) proves it
is injective for nonzero \(\kappa\) and verifies, for every vector \(w\),

\[
 \|1_{A\times S}Jw\|^2=\int_A\|1_S B_s w\|^2\,d\nu(s).
\]

The effects \(J^*1_E J\) for Borel events \(E\) and the additional failure
effect \(1-J^*J\) form a normalized measurement.
[ClockPOVM](ClockPOVM.lean) proves positivity and countable additivity
of every matrix element. For unit inputs, the successful log-volume
measure is \(\|B_sw\|^2 d\nu(s)\). Its conditional shape probability is

\[
 \frac{\|1_S B_s w\|^2}{\|B_s w\|^2}
 =\frac{\int_S|\Psi(e^s,x)|^2\,dx}{\int|\Psi(e^s,x)|^2\,dx}.
\]

[VolumeBorn](VolumeBorn.lean) proves this identity for compact packets.
The rectangle identity gives a version of the conditional law even for a
continuous \(\nu\), where a single exact value can have zero probability.
Neither \(\nu\) nor the attenuation factor is uniquely selected by the
constraint. The observation protocol, including which outcomes are kept,
matters. The charge inner product alone does not fix it.

## What the readings identify

For nonzero real nonnegative compact \(C^2\) packets the normalized shape
law distinguishes **all** \(V>0\), including \(V\) and \(1/V\).
The support front determines \(|\log V|\). The amplitude near the front
removes the remaining ambiguity. [The finite protocol](ConeRead-notes.md)
turns this into a uniform bound for repeated preparations at a common
volume on a known compact positive range. It gives no exact single-shot
readout and no numerical calibration table.

There is a separate sign ambiguity. [VolumeOrientation](VolumeOrientation.lean)
proves that reversing the initial normal momentum \(\kappa\) conjugates
the solution for any real initial data. The two orientations give identical
position distributions at every volume. In particular recovering the
signed offset from \(V=1\) does not select expansion over contraction.

The [large-action comparison](TENSOR-LIMIT.md) extends the measurement
identity to all square-integrable \(C^2\) initial shapes. For the selected
Gaussian it proves a quantitative reading from one fixed threshold per
copy on \(1\le V\le T\).
