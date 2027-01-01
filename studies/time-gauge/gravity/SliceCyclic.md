# Local vanishing for arbitrary vectors of a semibounded unitary group

Import `SliceCyclic` and open `ADM.Slice.Cyclic`.
Assume `GroupLaw U` and `GroupLaw.Lower U c`, with any real energy floor.
For arbitrary Hilbert vectors \(x,y\), `rigid` proves
\[
  \left(\forall t,\ |t-m|<d\ \Longrightarrow\
      \langle y,U(t)x\rangle=0\right)\ \Longrightarrow\ \langle y,x\rangle=0
  \qquad(d>0).
\]
`rigid_all` translates the initial vector to obtain the conclusion at
every real time. `vanish` applies to any bounded complex-linear map
\(A:E\to F\) into another complex Hilbert space. If \(A U(t)x=0\) on
that interval, it vanishes for all \(t\). The proof tests the scalar
identity with \(y=A^* A U(t)x\).

## Removing the domain assumption

`SliceCyclicApprox` uses the entire orbit
\(X_\sigma(z)=(\sigma\sqrt\pi)^{-1}\operatorname{heat}(U,x,\sigma,z)\).
Its value at zero converges in norm to \(x\). The shifted coefficient
\(f_\sigma(z)=e^{cz}\langle y,X_\sigma(z)\rangle\) is bounded on the
closed right half-plane by \(\|y\|\|X_\sigma(0)\|\). Applying the same
energy-floor estimate to the difference of the two analytic orbits gives
\[
  |f_\tau(z)-f_\sigma(z)| \le
    \|y\|\|X_\tau(0)-X_\sigma(0)\|,\qquad \Re z\ge0 .
\]

`SliceCyclicLimit` divides by \(1+\|y\|\|x\|\) to obtain the eventual
unit bound. On the prescribed imaginary-axis interval exact vanishing
of the original coefficient bounds the numerator uniformly by
\(\|y\|\|X_\sigma(0)-x\|\). The imported `band` theorem from `SliceCyclicBand` therefore
gives \(f_\sigma(r)\to0\) for each \(r>0\). The difference estimate now
bounds \(|f_\tau(r)|\) by \(\|y\|\|X_\tau(0)-x\|\). First take \(r\downarrow0\)
at fixed \(\tau>0\), then take \(\tau\downarrow0\).

No norm, domain or mean-energy restriction is placed on the input vectors.
This implication requires an exact zero on an open interval. It gives
no numerical lower bound on signals that are small but nonzero.
