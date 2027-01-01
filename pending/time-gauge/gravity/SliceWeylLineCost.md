# Energy cost of a persistent forbidden line

Import `SliceWeylLineCost` in namespace `ADM.Slice.Tidal.Fock.Line.Cost`. For a rational probe frequency \(r\notin2\mathbb Z\), a neutral radiative unit vector \(v\), a bounded contraction \(A\), and any \(T>0\), `finite_time` gives

\[
 |B_T(r;A,v,v)| \le \frac{C(r,B)}{T} +
       2\sqrt{1-\mathrm{Low.weight}(B,v)} .
\]

Here `Line.coefficient` uses the average over \([0,T]\) with probing exponential \(e^{irt}\). The constant `budget r B` sums \(2/|r+E_\mu-E_\nu|\) over the finite square of radiative occupations with energy at most \(B\). Only neutral indices can contribute to the signal. Their denominators are nonzero by `Parity.rational_gap`. The formula uses Lean's total division for any zero denominator at irrelevant charged indices, whose components vanish identically. No uniform spacing as \(B\) increases enters the proof.

The omitted component of the preparation has squared norm \(1-\mathrm{Low.weight}(B,v)\) by `residual_sq`. Removing it in the first and then the second slot costs at most twice its norm. The low-low terms use the explicit detuning estimate and the contraction bound.

Fix \(a>0\). For each fixed \(B\), `uniform_escape` gives one large-time threshold valid for all preparations and detectors. If the signal is at least \(a\), at least \(a^2/16\) of the squared norm lies above \(B\). Theorem `escape` permits a family of states, operators and durations along any filter. Theorem `energy_diverges` proves divergence of the positive mean generator energy for families in its domain, by the lower bound \(B(1-\mathrm{Low.weight})\). Use `unit_forbidden` for the unit frequency. A complete loss of low-energy weight and a divergence rate do not follow from these estimates.
