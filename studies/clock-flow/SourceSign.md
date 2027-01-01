# One hidden bit suffices to reproduce the complete clock experiment

[Study 26](README.md) · [Two clocks](Shifts.md) · [Keeping the clocks](Coherence.md) · [Notebook alone](Interference.md) · [Inventory](lean.tsv)

**Even the full quantum output of the coherent two-clock comparison has an exact explanation using a sharp question and a source-dependent sign.** The sign is correlated with the occupied energy. A sign independent of that energy fails. Both accounts can give exactly the same notebook when the clocks are hidden.

## The additional freedom

The balanced input is the equal mixture of $|00\rangle$ and $|11\rangle$. Write $R_+,R_-$ for their rank-one densities. Both lie in the same zero sector. The relative shift acts as $+1$ on the first vector and $-1$ on the second.

Use the [decoder](Twins.md) for each command. Ask the one sharp binary question on the clocks. For one command let the two labels agree, and for the other let them disagree. Keep the command in superposition. Multiply the disagreeing arm by a sign $d$. Denote the resulting isometry by $W_d$. The sign has no effect on the frequencies for either definite command.

The alternative source carries a hidden classical bit $b$ with the clock state $R_b$. Equivalently, it is the stationary block-diagonal density with blocks $R_+/2,R_-/2$ and a neutral bit. The command is independent of this bit. The phase convention used by the reader is allowed to depend on the bit. Keep $d=b$ and discard the bit. The resulting joint density on **both clocks, the command and both answers** is
$$
 X=\tfrac12 W_+ R_+ W_+^\dagger+\tfrac12 W_- R_- W_-^\dagger .
$$
This equals the entire output of the proposed two-contact experiment. Even an arbitrary joint measurement on all these registers agrees. The occupied clock state changes the sign of one command amplitude in precisely the way the shift would. The sharp questions and the encoded outputs respect the original constraint.

The hidden bit supplies information to the phase control. Neither the common sharp reading with fixed phases nor its [fixed changes of answer basis](Interference.md) permit such dependence. This is an explicit alternative with a different physical resource. The proof does not assert that the resource exists.

## What was determined uniquely?

Within this decoder family the columns of $W_+$ and $W_-$ are orthogonal across signs. Each is an isometry. Hence in **any** expression
$$
 X=W_+ B_+ W_+^\dagger+W_- B_- W_-^\dagger,
$$
one can recover $B_d=W_d^\dagger X W_d$. Equality to the clock output forces $B_+=R_+/2$, $B_-=R_-/2$. There is no restriction here to density matrices diagonal in the energy basis. The uniqueness concerns the two source blocks for this pair of isometries. Other physical realizations may exist.

For an independent sign with *any* bias, the [earlier joint measurement](Coherence.md) accepts with probability $1/2$ instead of $1$. The extra bit has to be correlated with the energy for this account to work.

## The observable cost of an imperfect bit

Let $p$ be the probability of a wrong sign on $|00\rangle$, and $q$ that on $|11\rangle$. The sectors have equal prior weight. A wrong sign does not spoil stationarity. It changes which observations agree.

| What the resident sees | Statistic | Exact equality to the clock prediction |
| --- | --- | --- |
| Notebook including the command | Twice the sum of entries of its off-diagonal command block is $q-p$. | The **whole notebook** agrees iff $p=q$. |
| Notebook and both clocks | A single sharp projection accepts with probability $1-(p+q)/2$. | The **whole joint state** agrees iff $p=q=0$. |

The projection is the sum of the two rank-one correct-sign outputs. All four outputs, including the wrong signs, are mutually orthogonal. The projector commutes with the total charge. Thus even $p=q=1$ gives the right notebook and an orthogonal joint state. Access to the remaining clocks matters as much as access to the phases.

[Arbitrary hidden phases](PhaseLaw.md) must also agree with the operation on each source component. Two individually successful explanations need not combine into one.

## Verification

* [Equality on a component](formal/SourceSignAgreement.lean), [exact reconstruction](formal/SourceSignClock.lean) and [conservation and the sharp decoder](formal/SourceSignReader.lean).
* [Orthogonal isometries](formal/SourceSignOrthogonal.lean), [inverse](formal/SourceSignInverse.lean) and [uniqueness and independent signs](formal/SourceSignRequired.lean).
* [The sharp projector](formal/SourceSignProduct.lean), [error law](formal/SourceSignNoise.lean), [all symmetric errors](formal/SourceSignReduce.lean) and [the notebook criterion](formal/SourceSignBalance.lean).
* [Numerical check](checks/source_signs.py) compares full matrices on both clocks and three record bits, and tests both laws at 121 combinations of error rates.
