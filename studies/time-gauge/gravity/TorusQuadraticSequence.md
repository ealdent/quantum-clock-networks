# Several readings of one nonlinear launch

Import `TorusQuadraticSequence` and open `ADM.Quantum.Osgood.Quadratic.Sequence`.

For a fixed width ρ, chart window w, compact set K of neutral vectors and finite list of operations, `ordered_limit ρ w Ls hK he` gives one positive Planck threshold. Below it, the actual product applied to any vector in K differs from the limiting product by less than ε in Hilbert norm. The bound is uniform in all matched frames and in every independent assignment of times in the chart interval. A schedule τ uses only its first `Ls.length` entries. The first listed factor acts last. All factors refer to the same launch at zero.

* `finite ρ w hp hb hc` accepts a uniformly bounded, strongly continuous operation P(t) on one fixed finite support. Different factors may use different supports. The comparison is between the nonlinear pullback of P(t) and `transport s c A 0 t (P t)`. The stronger one-factor `family_limit` permits any compact calibration parameter independent of the interrogation time.
* `fixed ρ w hp` is the constant finite-support case.
* `closed ρ w P` accepts a fixed element of the norm-completed wave algebra. The limit uses `closedDynamics w (origin w) t P`. The one-factor estimate is `closed_limit ρ w P hK he`.

The proof of `variable_limit` uses the existing hybrid approximation on K and its compact image under the limiting operators. Strong continuity and a uniform bound suffice for joint continuity of the action. Norm approximation by finite-support instruments and the isometry of the extended dynamics give the completed case. For products, `compact_outputs` bounds the set of all limiting tails on K by a compact set. One replaces the tail first and uses the next operator's norm bound to control its error. This preserves the order of noncommuting factors.

The limit is strong, uniform on compact input sets. The proof gives no operator-norm limit or threshold uniform over arbitrary changes of word length, support, or detector path.
