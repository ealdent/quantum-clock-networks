# Which operations follow from a few fixed devices?

[Study 26](README.md) · [Unrestricted couplings at fixed charge](RelativeSpace.md) · [Two-site control](JointChoice.md)

Energy conservation allows a large set of operations on one stationary sector. A resident may have access to much less. Here is an exact intermediate case. **The locations of the zero entries in a set of reversible devices determine both the entire group they generate with phase controls and the finest deterministic reading they preserve.** Amplitudes still matter for the cost of making an operation.

## Physical input

Take finitely many distinguishable basis labels. Supply

* the ability to give any one label an arbitrary complex phase of modulus one,
* one or more specified unitary matrices, with their inverses,
* closure under finite composition, including doing nothing.

There is no elapsed time, free evolution, continuous path or limit of physical operations in this definition. Products describe compatible connections of outputs to inputs. Their order matters. Treating a product as something an experimenter can execute is a separate physical assumption. Even access to all phases is a strong assumption.

## Two finite tests

Start with each label in its own class. Use every device $U$ and its adjoint. Whenever $i$ and $j$ are in the same class and $U_{ai}U_{bj}\ne 0$, merge $a$ and $b$. Take the equivalence closure and repeat until stable. For finitely many devices with decidable zero tests this terminates because each change decreases the number of classes.

1. **Within each class all unitaries are possible independently.** In particular arbitrary control is possible exactly when there is one class. A pair shares a class precisely when some available matrix has a column nonzero at both labels.
2. **Between classes each device acts as one permutation.** Compute this permutation from any nonzero entry of each input column. Generate the finite permutation group on the classes. A target is possible exactly if it is unitary and *one* permutation in this group accommodates every nonzero entry simultaneously. Thus two disjoint swaps that can only be made together do not count as independent controls.

[The exact test in Lean](formal/MixTable.lean) uses equivalent Boolean tables on the original labels. A table contains the whole destination class for each column. Multiplying tables by relational composition agrees with taking the table of the product. Quantum interference may cancel particular entries, but cannot empty a unitary column. The result is a finite mathematical criterion. For unrestricted real inputs an exact zero test need not be a computable procedure.

## Why there is an actual finite synthesis

Call a unit vector $v$ available when it is a column of an available matrix. Conjugating a single-label phase gives

$$
 S_v(z)=I+(z-1)vv^\dagger,\qquad |z|=1.
$$

Suppose $v$ has nonzero amplitudes at $a,b$. We want a two-level operation that leaves **every** other label alone.

1. Replace $v$ by $S_v(\mathrm i)e_a$. The new weight at $a$ is $(1-p)^2+p^2\ge1/2$, where $p=|v_a|^2$. All other nonzero entries stay nonzero.
2. For an unwanted coordinate $k$ of the current vector $u$ with weight $q\le1/2$, take $\operatorname{Re}z=(1-2q)/(2(1-q))$. Then $S_u(\bar z)D_k(z)u$ has zero at $k$ and all the other entries are multiplied by $1-z$. Here $D_k(z)$ is the supplied phase. Repeat, concentrating again if needed.
3. With only $a,b$ left, let the weight at $b$ be $0<r\le1/2$. The weight at $b$ in $S_u(z)e_a$ can be any $t$ in $[0,4r(1-r)]$ by choosing $\operatorname{Re}z=1-t/(2r(1-r))$. So one can reach $\min(2r,1/2)$ and in finitely many repetitions hit $1/2$. Now any splitting is possible, including exact zeros. Two phase choices give the requested complex amplitudes. The final operation fixes the complement.

This proves that a shared column permits arbitrary two-row elimination. It also proves that sharing a column is transitive, by using an exact exchange. To see that this relation survives a device, check whether either input column already hits both desired outputs. Otherwise a two-label superposition reaches both without cancellation. The relation therefore contains every merge in the test. Conversely induction on matrix products shows that each available column stays within one final class.

Eliminate entries and correct phases one column at a time inside each class. For a general target $T$ choose a word $V$ giving its class permutation. Then $TV^\dagger$ acts within the classes and the elimination applies. There is no uniform bound on the number of uses in this argument. A tiny nonzero entry and an exact zero can give different answers.

## A reading obtained from the controls

Use the classes as readings and let $P_x$ project onto the span of class $x$. Every available word $U$ induces a permutation $\sigma_U$ with

$$
 P_{\sigma_U x}U=UP_x,\qquad
 \operatorname{tr}(P_{\sigma_U x}U\rho U^\dagger)=\operatorname{tr}(P_x\rho).
$$

This includes inputs coherent across readings. If any other assignment of readings to the original labels predicts just one successor for every device and its inverse, it must be constant on each class. Hence it factors uniquely through the recovered reading. A reading can be trivial, or all its permutations may be identities. A physical clock would additionally require a process that actually advances it.

## Context and evidence

The general classification of subgroups of the complex unitary group containing the diagonal group has a long history. See [Borevich and Krupetskii](https://www.mathnet.ru/php/archive.phtml?jrnid=znsl&option_lang=eng&paperid=1818&wshow=paper). The proof above gives a direct synthesis from the specified matrices. Compare [Albertini and D’Alessandro](https://arxiv.org/abs/1006.2405) on controllability of coined walks with vertex-dependent controls. [Álvarez-Vizoso and Barral, v3](https://arxiv.org/abs/2510.19397v3) study a different question where the number and placement of layers are fixed. No priority claim is made.

* [Controls](formal/MixGates.lean), [columns](formal/MixColumn.lean), [concentration](formal/MixMass.lean), [phases](formal/MixChord.lean), [elimination](formal/MixErase.lean), [two labels](formal/MixSparse.lean), [balancing](formal/MixBalance.lean), [steering](formal/MixPlane.lean).
* [Moving two amplitudes](formal/MixPush.lean), [equivalence](formal/MixRelation.lean), [row operation](formal/MixPivot.lean), [column reduction](formal/MixReduce.lean), [synthesis](formal/MixExact.lean), [tables](formal/MixTable.lean), [universality](formal/MixFull.lean).
* [Finest reading](formal/MixClock.lean), [Born probabilities](formal/MixProbability.lean), [numerical synthesis and sparse examples](checks/mix_controls.py). The numerical tolerance is only for checking examples.
