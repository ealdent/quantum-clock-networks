# Which quantum observables have finitely many orientations?

[Study 26](README.md) · [Deriving the available controls](MixControl.md) · [Finite-orbit bound](PhaseGap.md)

The equivalence classes in the [control test](MixControl.md) initially concerned labels on one basis. Could an observable in some other basis work better? Allow **any** matrix $A$. Consider all the orientations $UAU^\dagger$ as $U$ ranges over the allowed operations, including all single-coordinate phases.

**There are finitely many such orientations exactly when $A$ is a function of the recovered reading.** That is, $A=\sum_x a_x P_x$. In particular, if finitely many quantum effects are permuted by every operation, each effect is a function of that one reading. The statement also applies to a finite menu of different tests if all their individual effects stay in a finite set. If the effects form a POVM, their values on each block are nonnegative and sum to one, so the measurement can be simulated by reading the block and sampling the indicated classical distribution.

## Sensitivity

Suppose $m$ matrices approximate all these orientations with absolute error at most $\epsilon$ in **every entry** in the control basis. The representatives need not be available operations or even Hermitian.

* Every off-diagonal entry in every orientation has modulus at most $m\epsilon$.
* Any two diagonal entries within a class differ by at most $2m\epsilon$.
* Hence some function of the reading agrees with $A$ to within $2m\epsilon$ entrywise.

Rephasing just one of the two coordinates turns the off-diagonal entry through a whole circle. Apply the [finite sample bound](formal/StaticPhase.lean). For the second assertion, apply the balanced two-level change of basis inside one class. The difference of the two original diagonal entries is the sum of the two new off-diagonal entries. For the last assertion, choose a representative in each class. For $\epsilon=0$ the converse follows because the group permutes finitely many classes.

These estimates concern approximation to the entire orbit with a fixed number of representatives. They do not turn a noisy calibration of the device matrices into a certificate about their exact zeros. The norm is entrywise and the resulting operator norm bound can depend on the dimension.

Lean proves [the balanced basis change](formal/MixBlend.lean), [the error estimates](formal/MixCover.lean) and [the finite-orbit equivalence](formal/MixFinite.lean). The POVM interpretation uses the usual positivity and normalization of effects.
