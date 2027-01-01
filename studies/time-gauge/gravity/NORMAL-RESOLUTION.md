# Testing the force on just one state

The [matter](NORMAL-MATTER.md) and [pure metric](NORMAL-CURVATURE.md) arguments generate a fixed symmetric \(B\) and translations \(P\) of positions \(Q_n\) on a common invariant space. Earlier we assumed a single finite order controlling \(Q_n\) on the entire space. This version asks for growth on **one vector** only. It uses the same smooth smearing in every candidate theory and only finitely many rational filters at each tested frequency.

Let \(k=0,1,\ldots\), \(n=(k+2)^2\), \(c_n=n^{-2(k+1)}\) and \(f=\sum_k c_n\sin(nx^0)\). The [fixed smearing](NormalWeakSequence.lean) is smooth. With \(P\) the associated translation we have
\[
             i[B,Q_n]=n^2 Q_n,\qquad i[P,Q_n]=c_n\,1 .
\]
Take a unit vector \(x\). For \(m=3k+4\), ask for \(z_i\) in the same domain satisfying
\[
       (1+t_i^2 Q_n^2) z_i=x,\qquad t_i=n^{i-(k+1)},\quad 0\le i\le m .
\]
Only these vector equations are required. They hold in a multiplication representation whose domain retains the filtered vectors. An arbitrary polynomial space need not contain them.

## Finite estimate

For every such \(k\), [NormalResolveCost](NormalResolveCost.lean) gives
\[
 \boxed{ n\le n^{-k}\|Q_nx\|+3(k+2)\|Bx\|+2\|Px\| . }
\]
Hence, if the filters are available at arbitrarily large \(k\), the ratio \(\|Q_nx\|/n^k\) must exceed any fixed bound eventually along those \(k\). Even one vector of finite distribution order in this direction is excluded. This applies to either recovered force by [NormalResolution](NormalResolution.lean). No subtraction involving the cosmological constant or the scalar potential appears in the final inequality.

## Derivation

Write \(T=tQ_n\), \(z+T^2z=x\), \(u=Tz\), \(s(t)=\mathrm{Re}\langle x,z\rangle=\|z\|^2+\|u\|^2\), with the inner product linear on the right. Both norms are at most one. The [squeeze](NormalResolvent.lean) and [translation](NormalResolventShift.lean) identities give
\[
 \mathrm{Im}\langle Bx,z\rangle=n^2\|u\|^2,\qquad
 2\,\mathrm{Im}\langle Px,u\rangle=t c_n(\|u\|^2-\|z\|^2).
\]
In particular \(\|u\|^2\le\|Bx\|/n^2\). At the initial resolution \(1-s(t_0)\le t_0\|Q_nx\|\), while \(t_m c_n=n\) gives \(s(t_m)\le2\|Bx\|/n^2+2\|Px\|/n\). Subtracting consecutive vector equations yields
\[
 s(t_i)-s(t_{i+1})=(n-n^{-1})\mathrm{Re}\langle u_{i+1},u_i\rangle
                  \le\|Bx\|/n .
\]
[NormalResolveStep](NormalResolveStep.lean) proves the comparison and [NormalResolveGrid](NormalResolveGrid.lean) sums it. This proof works directly in a positive semidefinite realization. It requires no probability law, spectral theorem, self-adjoint extension, global inverse or differentiable functional calculus.

The [bounded weak test](NORMAL-WEAK.md) has different hypotheses. It can avoid these domain products and all field moments at the price of weak chain rules on prescribed bounded functions of a metric reading.
