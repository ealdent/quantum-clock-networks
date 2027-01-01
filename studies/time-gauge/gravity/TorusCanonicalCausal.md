# Comparing two tidal pulse orders with a gravitational clock

Import `TorusCanonicalCausal`. All results below are in
`ADM.Quantum.Osgood.Quadratic.Canonical.Causal`.

## Observable signal

The two system unitaries are the actual reduced, nonlinear Heisenberg kicks
\(U=M.\mathrm{fire}(N,p,b,y,h,\beta,r,l)\) and
\(V=M.\mathrm{fire}(N,q,d,z,h,\beta,t,j)\).
Each kick exponentiates a bounded self-adjoint meter at the current
resolution. The apparatus uses one
fixed kick per setting, conjugated by the nonlinear propagator.
`Question.present_kicks` identifies the same experiment on the slice at
a supplied offset \(u_0\), using evolution from that slice to each offset.

For \(c\ne0\), `program` chooses one diverging cutoff schedule for both
profiles. Write \(k=\mathrm{Measurement.signal}(p,q,b,d,s,c,r,t,y,z)\)
and \(\omega=\exp(-ljk)\). The scalar \(k\) is purely imaginary.
`uniform` and `Report` give

\[
  \|UVx_h-\omega VUx_h\|<\varepsilon,\qquad
  \big|\|[U,V]x_h\|-|\omega-1|\big|<\varepsilon
\]

for sufficiently small positive \(h\), with the second assertion for
unit inputs. Here \(x_h=M.\mathrm{state}(h,x)\). The threshold works for
all matched frames, both offsets in the chart, bounded strengths,
compact sets of positions and arbitrary compact sets of radiative Fock
inputs. No particle bound is imposed on the inputs and neither product
projects or re-encodes the intermediate vector. This is strong convergence
on the specified families. No operator-norm convergence on the entire
neutral Hilbert space is asserted.

The commutator norm alone is not a statistical discriminator. For any
finite POVM, even one varying with \(h\), `Report.ordinary` bounds the
sum of absolute probability differences after the two separate orders by
\(2\varepsilon\). Instead `controlled_apply` implements a qubit
interferometer. Its output amplitudes are
\((UV\pm\zeta VU)x_h/2\) with \(|\zeta|=1\).
`order_povm` and `Question.valid` prove positivity and normalization on
the neutral Hilbert space. The latter holds at every apparatus resolution.
For unit inputs the port-1 probability differs from
\(|\omega-\zeta|^2/4\) by less than \(\varepsilon\).
The signed port mean tends to the real or imaginary part of \(\omega\)
for \(\zeta=1\) or \(i\), respectively.

## Which separations are tested

* With \(\Delta=\mathrm{epoch}(t)-\mathrm{epoch}(r)\),
  \(\delta+\sigma+|\Delta|/2<\mathrm{chord}(y,z)\) implies a trivial
  limiting phase. At reference phase one, `spacelike` bounds port 1
  by \(\varepsilon^2/4\).
* At coincident centers in the same tensor slot the limiting signed mean
  for \(\zeta=i\) has free-time derivative
  \(-2lj\,\mathrm{gradient}(p.\mathrm{combine}(q),b,0)\) at zero.
  It is nonzero for any fixed nonzero strengths. `epoch_response`
  also gives its derivative in the chart coordinate. These are derivatives
  of the limit. For small nonzero \(|\Delta|\) bounded away from zero,
  `timelike` gives uniform positive lower bounds proportional to
  \(|\Delta|\) for the signed mean in magnitude and the commutator norm,
  and to \(|\Delta|^2\) for the reference-one count.
* Given \(\delta+\sigma<\mathrm{chord}(y,z)\), `contrast_exists`
  picks a positive offset as small as requested and tunes
  \(j=-\pi/(l\,\operatorname{Im} k)\) at coincident centers.
  With these same strengths and times, changing only the second center
  from \(y\) to \(z\) changes the limiting port-1 probability from one to
  zero. The strength need not remain bounded as the chosen gap shrinks.
  An antipodal center has chord one by `opposite`.

## One preparation carrying a clock

`together_exists` arranges the above comparison simultaneously with a
growing displaced `Spectrum.Protocol` clock. It uses compactness at each
fixed displacement and a diagonal choice, preserving the pulse schedule.
The clock and the pulses use the same neutral system. There is a single
clock instrument followed by the controlled order test. `joint_valid`
and `joint_register` give the joint POVM and its exact original tape
marginal. `Together.adaptive` allows the question to depend on the tape.
For a fixed question, `Faithful.conditioned` bounds the conditional
port error on any set of tapes by the protocol loss divided by its actual
mass. Rare records receive no uniform conditional guarantee.

`physical` constructs a chart, carrier layout, apparatus and clock for any
nonzero expansion parameter, width, compact input family and profiles
with the stated center separation. In each of two alternative settings
the probability of **both** displaying the supplied offset to accuracy
\(e\) and receiving the predicted port is at least

\[
  1-20\exp\!\big[-2n(e/(20G))^2\big]-41/n,
\]

eventually, where \(n\) is the tape length and \(G\) the decoder gain.
See `Together.success` and `penalty_limit`. In particular the success
probability tends to one for \(e=n^{-1/4}\). The two settings reuse the
same preparation rule, strengths, slots and times.

The clock display is an actual outcome. The slice and the two query
offsets in the order comparison are supplied controls, including access
to inverse evolution. Conditioning on display bins does not replace
those controls. There is no assertion of a causal switch implemented
solely by forward local evolution. The cone and exchange phase come
from the limiting smeared linearized tidal field. The result establishes
their observable response in the clipped reduced model, without assuming
exact finite-resolution locality or inferring full nonlinear spacetime
microcausality.
