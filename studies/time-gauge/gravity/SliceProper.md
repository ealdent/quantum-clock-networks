# Normal proper time from a finite shear reading

Import `SliceProper` and open `ADM.Slice.Proper`. All statements use an existing homogeneous `Quantum.Motion.Launch` on \([-T,T]\), with its nonzero shear kick, Einstein trajectory, margin inside the atlas, nonzero branch \(c\), and normalized gauge `b : Gauge u`. No new spacetime solution is assumed or constructed.

## Geometric calibration

`τ b γ` is the existing `Quantum.TorusAtlas.Homogeneous.proper`. The orientation is increasing logarithmic scale, and \(\tau(0)=0\). For a fixed spatial point \(x\),
\[
 \tau(t)=\int_0^t |N(\gamma(r),x)|\,dr,\qquad
 g_{(t,x)}((1,0),(1,0))=-\tau'(t)^2 .
\]
The homogeneous gauge has zero shift, so the fixed-point trajectory is normal. Negative values of \(t\) have negative signed elapsed time. `lapse_integral`, `normal_time` and `gauge_independent` identify the same function at every point and for every normalized gauge witness. `duration` identifies \(\tau(t)-\tau(r)\) for \(r<t\) with the maximum duration of the formalized causal tracks between these slices.

The atlas estimates already give the explicit constants
\[
 m=\frac{476}{125|c|},\qquad M=\frac{524}{125|c|},\qquad
 m|t-r|\le |\tau(t)-\tau(r)|\le M|t-r|.
\]
`rates`, `strict` and `comparison` establish these inequalities and strict increase on the full closed launch interval.

## Detector and inverse

`encode` clips a coordinate report to \([-T,T]\), then evaluates its precomputed slice expansion stamp minus the marked stamp. `meter_value` and `meter_proper` show that each table entry is exactly the normal proper time of the reported slice. `meter_effect` retains every effect of the finite shear POVM. Calibration uses the specified classical trajectory and the finite report index. It has no input from the unknown measurement time.

`decode` clips an arbitrary real report to the attained proper-time range and inverts there. Both directions are globally Lipschitz and continuous. In particular the inverse is measurable. `forward` and `reverse` transfer any fixed finite detector at unchanged confidence between coordinate precision \(d\) and proper precision \(Md\), or from proper precision \(d\) to coordinate precision \(d/m\). `records_iff` gives the uniform statement over every \(\tau\in[\tau(-T/4),\tau(T/4)]\). At reading \(y\) the orbit is \(U(\tau^{-1}(y))\). The proof imposes no translation group law in the new reading.

## Cost in the original generator units

Write \(e\) for worst-case failure probability and \(d>0\) for target proper-time error. `uniform_prepare` and `prepare` give a Hardy state on the strong domain with exact mean and finite spectral cap
\[
  \langle H\rangle=\alpha+\frac{2M\log(4/e)}{d},\qquad
  \|Hx\|\le\alpha+\frac{4M\log(4/e)}d .
\]
Here \(0<e\le1\), \(\alpha>0\), and \(d\le MT/2\). The same upper bound is the top of its frequency band, whose lower edge is \(\alpha\). The state can be chosen before the particular launch, gauge and grid for fixed \(c,T,d,e,\alpha\). The indicated uniform grid uses \(\lfloor 4MT/d\rfloor+1\) outcomes. If \(e<1\), `record_count` requires every successful finite table to cover the proper duration with intervals of length \(2d\).

For a unit vector in the strong generator domain of any strongly continuous unitary group with lower bound \(L\), `confidence_floor` and `energy_lower` require, when \(144d\le mT\),
\[
 e\ \ge\ \tfrac14\exp[-56(d/m)(\langle H\rangle-L)],
 \qquad
 \langle H\rangle-L\ \ge\ \frac{m\log(1/(4e))}{56d}.
\]
The first inequality excludes zero error there. The logarithmic lower bound is informative for \(e<1/4\). `clock` combines the two costs for a single positive-frequency preparation and the concrete finite meter. These are bounds in the energy conjugate to the original group parameter. The construction calibrates a homogeneous normal clock and makes no assertion for arbitrary inhomogeneous observers.
