# Distinguishing homogeneous launches

In `ADM.Slice.LaunchRate`, the lemma `speed` computes the derivative of every marked normalized shear component at launch,
\[
\frac{d}{dt} S_k(0)= 2 e^{-3s}N(0)p\,\delta_{kj}.
\]
Here \(N\) is the signed lapse in the chart velocity equation. The measured spatial metric contraction is \(e^{2(s+t)}S_k(t)\) at every point by `spatial_signal`. The forward-clock condition and lapse orientation imply \(cp<0\) by `orientation`. Thus opposite nonzero kicks cannot both be forward launches on the same branch.

* `SliceLaunchGap` proves `metric_gap` on a punctured neighborhood of zero for different shear slots regardless of the magnitudes. `gap` specializes to a requested positive time below any bound for distinct launches of equal absolute kick magnitude.
* `SliceLaunchGapAll` proves `speed_ne` and `all_gap` for any two distinct slot and signed kick pairs. Indeed equal velocities on the same slot imply \(N_1p_1=N_2p_2\). Substitution in the normal-rate equations yields \(c^2(N_1^2-N_2^2)=0\). The nonzero common branch and lapse orientation then force equal lapses and kicks.

The conclusions compare metric components in a common marked spatial basis and log-scale time. They allow independent gauge witnesses and observation points. They do not distinguish unmarked spacetimes up to isometry or assert that all real kicks give admissible launches.
