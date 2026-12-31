# What evolves when a single Hilbert implementation fails?

Fix a vacuum torus chart with log-scale offsets \(|r|,|t|\le a\), a shear width and matched wave widths. All clock unitaries below act on the full neutral sector. The two traveling directions, both polarizations, five homogeneous shears and all lattice frequencies remain in the physical Hilbert space. A local instrument here acts only on a finite set of **wave modes**. That condition alone says nothing about compact spatial support.

## From one finite comparison to one algebra

Write \(X_h(t)\) for the reduced nonlinear unitary, \(U_A(r,t)\) for the independent quadratic propagator on pairs in \(A\), and
\[
\alpha_{r,t}(P)= U_A(r,t)^* P\,U_A(r,t).
\]
The [graph theorem](TorusQuadraticSchrodinger.md) derives the strong equation on regular inputs and the [ladder calculation](TorusQuadraticAction.md) gives both traveling rows for \(U_A\). The [uniqueness theorem](TorusQuadraticImplement.md) specifies which tests on a proposed implementer fix it up to phase.

`TorusQuadraticInvariant` passes spectator commutation through the strong limit of the clipped quadratic approximants. For a bounded operation admitting the required ambient extension, `transport_supported` preserves its support. At launch the formula for two possible supports must agree by uniqueness of the [nonlinear strong limit](TorusQuadraticLocal.md). For nested supports it agrees at arbitrary endpoints by first reversing the launch map and then composing. Taking the union handles non-nested choices (`agree` in `TorusQuadraticConsistency`, Lean namespace `ADM.Quantum.Osgood.Quadratic`).

The algebra `instruments` requires finite support for an operation **and its adjoint**. This avoids assuming that an arbitrary ambient extension reduces the physical space. Each reading pair acts by an isometric star automorphism on this algebra and on its [operator-norm completion](TorusQuadraticClosure.md). The absence of a preferred region in `dynamics` follows from the support theorem.

## Strong convergence and an internal obstruction

The [two-reading estimate](TorusQuadraticTwoPoint.md) proves the strong Heisenberg limit for \(X_h(t)X_h(r)^*\) directly with initial data at \(r\), uniformly in both readings, compact input sets, norm-compact detector sets in `completed` and all matched frames. It does not insert a moving nonlinear vector into an estimate proved only on compact initial sets. For independently timed measurements referred to one launch, the [ordered product theorem](TorusQuadraticSequence.md) allows varying finite supports, strongly continuous bounded finite-mode detector paths and fixed completed operators.

On the other hand, [the escaping pair shift](TorusQuadraticSingular.md) converges strongly under \(\alpha_{0,t}\) to the scalar \(\sigma(t)=-\tanh t\). Put \(\mathcal C=\texttt{completed}\). `closed_price` states that for any bounded \(R\) on the physical Hilbert space,
\[
\sup_{P\in\mathcal C,\,\|P\|\le1}
\|R\alpha_{0,r}(P)-\alpha_{0,t}(P)R\|
\ \ge\ |\sigma(r)-\sigma(t)|\,\|R\|.
\]
Lean states the equivalent lower bound on every nonnegative uniform error budget. For \(r\ne t\), there is no nonzero bounded intertwiner (`closed_disjoint`).

For a candidate **inside** \(\mathcal C\), applying \(\alpha_{0,r}\) preserves norm and takes \(\alpha_{r,t}\) to \(\alpha_{0,t}\). Consequently `outer_price` gives
\[
\sup_{P\in\mathcal C,\,\|P\|\le1}
\|R P-\alpha_{r,t}(P)R\|
\ \ge\ |\sigma(r)-\sigma(t)|\,\|R\|,\qquad R\in\mathcal C.
\]
This rules out inner implementation at every distinct pair of readings (`outer`). The restriction on \(R\) in this second argument is essential to that proof. Neither statement forbids unitary dynamics at any positive \(h\).

## Which field variables are held fixed?

The obstruction compares the same reduced metric and momentum oscillators at both readings. A time-dependent canonical change can alter that question. A scalar-field example makes the distinction particularly clear. Compare [Gómez Vergel and Villaseñor](https://arxiv.org/abs/0712.1421) with [Cortez, Martín-de Blas, Mena Marugán and Velhinho](https://arxiv.org/abs/1301.4920). The latter give a conformally scaled, unitarily evolving quantization of the massless scalar on de Sitter space. [Agullo and Ashtekar](https://arxiv.org/abs/1503.03407) discuss a generalized notion of unitary evolution in a time-dependent background.

For compact flat spatial sections [Castelló Gomar and collaborators](https://arxiv.org/abs/1212.5677) use spatial symmetry and unitary dynamics to restrict canonical scalings and Fock representations. A [related analysis](https://arxiv.org/abs/1212.3947) allows a class of mode-preserving transformations involving momenta. These results concern specific scalar equations and transformation classes. They motivate testing the canonical variables directly here. They do not establish the claims for a nonlinear, translation-constrained wave sector. Our argument uses an explicit sequence of bounded neutral operations. It does not identify the charge-zero sector with an unconstrained canonical commutation relation algebra or assert a new general implementability criterion.
