# What a relative profile can tell us

Let the first clock read \(T_1=t>0\) and set \(d=T_2-T_1\). [OrbitReduction](OrbitReduction.lean)
classifies the profiles of this difference on the rotating family. We
choose the sector \(0\le d\le 1\), the Lebesgue inner product and the
Born rule. The interval length sets a unit.

* [Profiles](Profiles.lean) proves that globally differentiable profiles
  have dense image in \(L^2([0,1],dd)\). Two such profiles give the same
  vector exactly when they agree throughout the interval. Arbitrary
  completed vectors are equivalence classes modulo null sets.
* [ProfilesReadings](ProfilesReadings.lean) implements \(T_2\le c\) at
  \(T_1=t\) as the orthogonal projection onto \(d\le c-t\). In the
  normalized constant state its probability is
  \(F_t(c)=\max(0,\min(c-t,1))\). For \(0<s<t\), taking \(c=s+1\)
  gives certainty at \(s\) and a strictly smaller probability at \(t\).
* [ProfilesTime](ProfilesTime.lean) proves
  \(\sup_c |F_s(c)-F_t(c)|=\min(|s-t|,1)\). For an injective labelling
  covering the positive half-line, any calibration satisfying the
  project's uniform local proportionality and small-distance conditions
  (`Pace.Part`) is affine with nonzero slope. Orientation remains open.
* [ProfilesCoherence](ProfilesCoherence.lean) proves that the constant
  and \(e^{2\pi i d}\) profiles have identical threshold statistics.
  Projection onto the constant vector gives probabilities one and zero,
  respectively. It fails to commute with the midpoint test. Access to this
  coherent measurement is an additional physical assumption.
* [ProfilesMeasure](ProfilesMeasure.lean) shows that isometrically shifting
  unit-height interval packets on the whole line selects Lebesgue measure
  up to scale among locally finite measures. Lebesgue measure realizes
  these shifts. The restricted measure fails this postulate. A common
  shift of both clocks leaves \(d\) unchanged and cannot justify it.

On the whole line the accessible set is \(d>-t\). Extension by zero embeds
the chosen sector isometrically and preserves its probabilities after
conditioning, for every nonzero vector and every positive first reading.
Zero extension can lose differentiability at the endpoints. The result
concerns the completed Hilbert space. It assumes the clock variables and
leaves the choice of physical sector and observables open.
