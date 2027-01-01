# Two Einstein launches with a shared initial spatial metric

Import `SliceDistinct` and open `ADM.Slice.Distinct`. The construction
uses one atlas \(u\), one clipping window \(w\), one branch \(c\ne0\),
one initial log scale \(s\), and one marked shear slot \(j\).

## Data and dynamics

For every \(\delta>0\), `launches w j hδ` gives two actual
`Quantum.Motion.Launch` proofs \(q_1,q_2\) with
\(0<|p_2|<|p_1|<\delta\). Put \(v_i=\mathrm{initialSpeed}(u,j,p_i)\).
`Separated q₁ q₂` means \(v_2<v_1/8\). Both speeds are strictly positive
by the corresponding `Clock.forward`. The existence argument uses the
actual Hamiltonian Hessian. At zero canonical momentum the speed vanishes
and its momentum derivative is \((-4/c)\,2e^{-3s}\)
(`speed_zero`, `speed_derivative`). Continuity and the small-kick
launch theorem allow the second speed to be made arbitrarily small.
`initial_derivative` identifies \(v_i\) with the initial derivative of
the shear reading along the solution.

`same_metric` and `same_start` give identical initial spatial tensors and
configurations, including the scalar. `initial_momentum` reads
\(e^{-2s}p_i\) from the shifted momentum and `different_momentum` proves
the original ADM momentum tensors differ after adding the common volume
term. Thus the initial Cauchy data are distinct. `common_vacuum` supplies
the vacuum constraints on both certified intervals. The two launch proofs
also carry the existing `Launch.geometry` theorem for any atlas gauge,
including \(\mathrm{Ric}=(3c^2/16)g\).

## Separation and its scope

Write \(P_i(t)=\mathrm{Readout.pointer}(u,a,\gamma_i,j,t)\),
\(V_i=v_i/(2a)\), and \(T=\min(T_1,T_2)>0\). The metric reading uses
the fixed shear basis with the trace normalization of `Homogeneous.reading`.
`scale_agreement` proves the log scales are \(s+t\) and both squared
metric scales are \(e^{2(s+t)}\). `increment` proves for \(-T\le r\le t\le T\)
\[
 (P_1(t)-P_2(t))-(P_1(r)-P_2(r))\ \ge\ V_1(t-r)/2.
\]
`separation` takes \(r=0\). `candidate_gap` gives
\(|P_1(r)-P_2(t)|\ge V_1(|r|-|t|/2)\) on the respective intervals.
By the strict speed gap, `candidate_times` shows that matching signals
force either \(r=t=0\) or \(2|r|<|t|\).

`Marked d g₁ g₂` allows a positive metric multiplier \(d\) and a smooth
periodic displacement on the universal cover with a smooth periodic
right inverse. `marked_data` uses `Homogeneous.pull_rigid` to derive
equal signal and \(d=e^{2(t-r)}\). `no_relabel` excludes even one such
pullback at any common positive time. `marked_unit` forces both times
to be zero when \(d=1\). More generally, `marked_unique` gives at most
one matching pair of times for each fixed \(d>0\), even if different
spatial maps are used at the two pairs. Indeed equal multipliers force
equal elapsed increments, contradicting `signal_increment` for positive
increments with matching endpoints.

These conclusions concern marked torus slices on the certified intervals.
They do not classify arbitrary changes of torus marking or spacetime
diffeomorphisms, and no measurement model is assumed here.
