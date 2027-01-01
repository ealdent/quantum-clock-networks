# Bare radiative encodings under the full clipped clock

`ADM.Slice.Tidal.Fock.Nonlinear` uses the actual neutral evolution
\(U_h(t)=\texttt{clockU}\,(\texttt{atPlanck}\,\beta\,h)\,\rho\,w\,t\).
For every fixed isometric encoding \(J\), every radiative unit vector \(v\), and every
\(0<\delta\le a\), `encoded_distance` proves
\[
\left\|U_h(t)Jv-zJ\,\mathrm{flow}\bigl(\tau(t)\bigr)v\right\|\longrightarrow\sqrt{2},
\qquad \tau(t)=(-4/c)e^{-s}(1-e^{-t}).
\]
The limit as \(h\downarrow0\) is uniform over \(\delta\le |t|\le a\), all matched frames
and all phases \(|z|=1\). `encoded_compact` allows all unit inputs in a prescribed
norm-compact set. `tau_angle` verifies that multiplication by the site frequency gives
the existing mode angle. `tau_lag` gives twice this parameter for the pair phase lag.
`six_distance` and `reference_distance` specialize to the six-carrier and diagonal
encodings respectively at each fixed reserve index \(R\).

## Mechanism

`Pair.strong` controls the norm of the meter residual on a fixed unit state.
Normalization and a finite cover extend this to compact sets of arbitrary inputs.
For states at two times, move the self-adjoint meter across the inner product.
The difference of the two signals bounds the overlap times a positive gap whenever
the times stay apart. `separated` permits any intervening contraction commuting
with the meter. Setting one time to zero gives `compact_weak`. The exact norm
identity for unit vectors then gives the distance result. `path_distance` handles
any fixed continuous normalized target path, and `convergent_distance` permits a
norm-convergent family of preparations with unit limit.

`encoded_local` also permits output corrections depending on the Planck scale,
frame and time, provided they are contractions, preserve the norm of the target,
and commute with all physical pair matrix units outside a fixed finite set of
wave sites. There is no restriction on the five shear slots. This works because
the reader's modes eventually lie outside that set.

The conclusion concerns state-vector norm on the given clock window. The inner
limit is independent of fixed \(R\), so a subsequent limit in \(R\) leaves it
unchanged. The proof does not cover simultaneous growing codes, dressings on
the moving spectator band, or agreement of selected observable correlations.
At launch the two trajectories agree with phase one.
