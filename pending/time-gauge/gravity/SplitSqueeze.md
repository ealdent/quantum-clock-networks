# How far can one uniform squeeze take the flat ADM vacuum?

Use the [flat slice and uniform normal](SplitFlat.md) with \(N=n+1\) sites per direction and \(M=N^3\). The state \(\Omega\) is the Fourier oscillator vacuum in the same occupation Hilbert space at each cutoff. The [field substitution](SplitSqueezeBase.lean) is
\[
 q=I+dQ,\qquad p=drP,\qquad \hbar=d^2r .
\]
Here \(d,r>0\) can vary arbitrarily with the grid. `canonical` checks the commutation relation with the original symplectic form. Each Wick subtraction is transformed with its fields. The normal \(H\) is still the same polynomial in these substituted fields, with unit smearing. Its action on \(\Omega\) splits into \(r^2 K(d)\Omega+V(d)\Omega\). Its mean vanishes.

## Exactly when does a strong limit exist?

Write
\[
 Q_N=d^2\sqrt M\,N^2,\quad P_N=d^2 r^2\sqrt M,\quad
 \sqrt{Q_NP_N}=\hbar N^{5/2}.
\]

The [classification](SplitSqueezeExit.lean) `exit_iff` gives the following result for every refining sequence, also on every refining subsequence. For arbitrary complex scalar subtractions \(c_N\),
\[
 (H-c_N)\Omega\longrightarrow z
 \quad\Longleftrightarrow\quad
 Q_N\to0,\quad P_N\to0,\quad
 \exists c:\ c_N\to c,\ z=-c\Omega .
\]
The convergence is in norm. Moving the target vector cannot absorb a residual of finite nonzero size. The [separated detector](SplitFlatExit.md) sees curvature alone. Once this forces \(Q_N\to0\), the entire potential response vanishes in norm. The [on-site detector](SplitKinExit.md) then forces \(P_N\to0\). Both detectors have norm one and tend weakly to zero. The converse uses [the two upper bounds](SplitSqueezeBounds.lean).

Consequently a choice of uniform widths making \(H\Omega\to0\) exists **if and only if** \(\hbar N^{5/2}\to0\). One choice is \(r=N\), \(d=\sqrt{\hbar/N}\), which balances the costs. Equal widths require \(\hbar N^{7/2}\to0\). See [`optimal_iff`](SplitSqueezeSharp.lean). Balancing the two costs optimizes the power in this test. It need not minimize the exact norm at a given grid.

## The generator seen by a clock

For constants \(b,B>0\) independent of the grid,
\[
 \|(H-c_N)\Omega/\hbar\|\ \ge bN^{5/2}\quad(N\ge21).
\]
This [lower bound](SplitSqueezeGenerator.lean) holds for **every** uniform squeeze and every nonzero Planck scale, including parameters tending to zero. It uses [kinetic detection](SplitFlatKin.md), separation of the curvature response and [orthogonality across degrees](SplitSqueezeDilate.md) to handle arbitrarily large amplitudes without assuming a perturbation expansion. At the balanced widths, \(c_N=0\) and \(\hbar N^2\le1\), [`generator_upper`](SplitSqueezeUpper.lean) bounds the same norm by \(BN^{5/2}\).

The norm measures the instantaneous rate, with irrelevant scalar phases removed at \(c_N=0\). A divergent second moment alone gives no upper bound on the time to leave a neighborhood of the initial ray. Neither the energy tail of a possible unitary evolution nor the response of a wavelength-dependent or correlated Gaussian is fixed by this argument. This is a kinematical vacuum test. Solving all local constraints would require a physical inner product and a corresponding interpretation of clock readings.
