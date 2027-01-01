# Two local time advances and a weak spatial bracket

A lapse sets the rate of time advance at each spatial point. In the metric representation below, [`Dual.metric`](LapsePairMetric.lean) proves that every admissible pair of smooth lapses satisfies

\[
 l\,\partial_i m-m\,\partial_i l=0 \qquad (i=1,2,3).
\]

The spatial shift obtained by raising this covector with the inverse metric vanishes. The conclusion holds at zeros too. It gives no global proportionality across disconnected regions.

## What the proof assumes

Fix one nonzero state in a multiplication representation on smooth positive metrics. Write \(v=\sqrt{\det q}\), \(a=(1+v)^{-1}\), and let \(F_p\) multiply by \(A_p=M(pa)\), where \(M\) is normalized spatial mean. Both generators act on the state and on every smooth insertion \(F_p\psi\). No product of the two generators is needed.

* Each lapse satisfies the [weak kinetic contact identity](LapsePairSignal.lean) with the same nonzero coefficient.
* Separately, the velocities \(V_l(p)=H_l F_p\psi-F_p H_l\psi\) match, meaning \(V_m(p)=V_l(r)\) whenever \(mp=lr\).
* The [weak spatial law](LapsePairSpatial.lean) equates the antisymmetrized real cross form on the two inserted states to the state average of \(\beta(A_p D_r-D_p A_r)/2\). Here \(D\) is the actual first spatial variation of the insertion. Its current has finite state-weighted first moment of the spatial \(L^2\) norm.

## Why this obstructs independent lapses

On a patch with varying ratio \(m/l\), localized oscillatory tests detect a nonzero contact strength \(b\). The [energy inequality](LapsePairEnergy.lean) gives
\(3(b h_N)^2 \le (C+8\Phi_N)D_0\),
where \(h_N\) is the harmonic sum, \(\Phi_N\) the signed harmonic sum of cross forms, and the constants use only fixed inputs. The spatial law bounds the cross form uniformly on tests of bounded amplitude. Its sum therefore grows at most linearly in \(h_N\), a contradiction. Exchanging lapses handles patches where only \(m\) is nonzero at the chosen point.

This excludes a specific set of assumptions. A more singular spatial response or a different common domain requires separate analysis. See also the [single-lapse obstruction](LapseOne.md).
