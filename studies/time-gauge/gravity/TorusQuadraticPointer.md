# A fixed self-adjoint reading at each finite resolution

`ADM.Quantum.Osgood.Quadratic.Pointer.read n` is the existing
`Pair.reader n` packaged in `instruments`. It uses \(n+1\) disjoint axial
wave pairs of frequencies \(n+1,\dots,2n+1\), at one polarization. On
each pair, `down i n` lowers the two occupations together up to occupation
\(n\). The probe is the self-adjoint part of their arithmetic mean. It has
norm at most one, and its definition is independent of the unknown time,
Planck parameter, input, window and matched frame.

## Algebraic limit

`band_fits` transfers the one-site vacuum formula to simultaneous tests in
the common finite band by consistency of the finite-region dynamics.
`vacuum_bound` gives the squared residual bound

\[
 \left(n^{-8}+\frac{2}{|\mathrm{scale}(s,c)|\,n}\right)^2
   + \frac{1}{2(n+1)}
\]

for all sufficiently large \(n\), uniformly in the reading. This reuses
`Pair.time_error`, including the variance estimate from commuting distinct
sites. No independence of the state is required. The bands eventually
avoid every fixed finite support. The vacuum estimate then transfers by
density to each neutral vector. A finite net in any compact input set \(K\)
gives `read_uniform`,

\[
 \sup_{x\in K,\ |t|\le a}
 \|(\alpha_{0,t}(T_n)+\tanh(t)I)x\|\longrightarrow 0 .
\]

Here \(T_n=\mathrm{read}(n)\) and \(\alpha\) is `dynamics`. `far`,
`central` and `evolved_central` give eventual exact commutation with each
fixed finite-region test, also after any two-endpoint limiting transport.

## Nonlinear observations

`transfer` is the compact-set estimate under the actual nonlinear dynamics
at arbitrary launch and readout times for fixed \(n\). For launch zero,
`actual_uniform` gives \(\|(T_n+\tanh(t)I)X_h(t)x\|<\varepsilon\)
uniformly on \(K\), the full window and all matched frames. First choose
\(n\) sufficiently large. For each such \(n\), take \(h\) sufficiently
small. `phase_uniform` allows arbitrary unit scalar phases. No arbitrary
joint choice \(n=n(h)\) is inferred from this order of limits.

`local_cross` proves uniform vanishing of
\(\langle X_h(r)x,P X_h(t)y\rangle\) for \(|r-t|\ge\delta>0\), with
\(x,y\in K\), even for two independent matched frames and every \(P\) in a
norm-bounded ball of operators supported on a fixed finite region.
`orthogonal` takes the identity test. `uniform_cross` allows any norm
compact family of probes from the completed algebra. These statements
concern matrix elements against the specified tests. They imply no loss
of unitarity or exact orthogonality at finite \(h\).
