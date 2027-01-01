# A clock experiment on the positive-mass solution space

Use two parametrization clocks at the asymptotic ends of a vacuum
Schwarzschild spacetime. Write \(u=\tau_+\), \(v=\tau_-\), \(s=u-v\).
Use \(G=c=\hbar=1\) and a fixed unit of mass. The boundary equations come
from [Kuchař, Eqs. (191)–(192)](https://arxiv.org/pdf/gr-qc/9403003#page=45).
The log-mass representation follows
[Varadarajan, Eqs. (89)–(90)](https://arxiv.org/pdf/gr-qc/0011071#page=17).

## What the equations determine

[SchwarzschildClock.lean](SchwarzschildClock.lean) combines the bulk theorem
`Quantum.dirac_iff_mass` with both end constraints
\((\pm\pi_\pm+m)\Psi=0\), where \(\pi_\pm=-i\partial_{\tau_\pm}\).
`Schwarzschild.Clock.solution_iff` proves the general pointwise solution
and its converse for every allowed embedding \(X\) and positive mass,

\[
 \Psi(u,v,m,X)=e^{-i(u-v)m}f(\log m).
\]

Choose the physical norm in \(H=L^2(\mathbb R,dx)\), \(x=\log m\).
Every vector has a solution representative. Two solutions give the same
vector exactly when their initial profiles agree almost everywhere.
Evaluation at any allowed embedding gives \(W(s)f\) almost everywhere,
where \(W(s)\) multiplies by \(e^{-is e^x}\). This group is strongly
continuous and unitary on all of \(H\). Both derivatives hold in Hilbert
norm on continuous compactly supported packets (`strong`).

## Which observations can tell the difference

[SchwarzschildClockReadings.lean](SchwarzschildClockReadings.lean) proves
that every nonzero physical state \(y\) gives a binary test. Prepare
\(W(s)y\) and project onto the ray of \(W(t)y\). Success is certain for
\(s=t\) and strictly less likely otherwise. For distinct readings each
fixed relative phase occurs on a countable set of log masses, which
cannot support a nonzero square-integrable state.

This projection mixes masses. All bounded functions of mass commute
with the evolution and give constant statistics (`mass_commutes`, `frozen`).
Whether the measuring algebra permits mass mixing depends on the boundary
conditions, as discussed by [Marolf](https://arxiv.org/pdf/gr-qc/9510023#page=8).

[SchwarzschildClockTime.lean](SchwarzschildClockTime.lean) exhibits a
nonzero solution. For compact packets the overlap decays in either
direction. The square root of the failure probability is the distance
between the two projections. With one pair of readings for each real
difference, `relative_time` proves that this distance calibrates \(s\)
uniquely up to offset, scale and orientation under `Pace.Fits`.

The clocks, their end constraints, and the physical measure are supplied.
The theorem recovers a relative end time from transition statistics.
It does not derive a local clock, impose asymptotic falloffs on the bulk
embedding domain, or resolve the choice of physical observable algebra.
