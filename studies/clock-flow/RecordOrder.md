# Can a resident decide which record was made first?

[Study 26](README.md) · [What a signal rules out](Tag.md) · [A fixed list of answers](Answers.md) · [Many records](Schedules.md)

**With no independently varied settings, either order works in the model below.** The two realizations can have identical output amplitudes on every input, including the phases between records. With settings, a test on one stationary state gives exactly which orders work. It can leave one, both or neither. Even if it leaves just one, the same data still have a stationary joint description.

## What an order means here

Take a finite quantum system and two record labels $a,b$. The settings $s,t$ are classical alternatives. For each combination specify a matrix $K_{st ab}$ acting on the system. Assume $\sum_{a,b}K_{st ab}^\dagger K_{st ab}=I$ at every $s,t$. The matrices may be singular, noncommuting or zero. Each label resolves one amplitude. Unobserved Kraus labels can be included in a finer record. A test using a hidden label needs access to it or a separate argument about the coarse observation.

In the **A first** hypothesis a unitary chosen using $s$ couples the system to a ready pointer A. A second unitary may use $s,t,a$ to couple the system to ready pointer B. The first label is preserved. The circuits must reproduce the matrices $K_{st ab}$, including their phases. They may keep A coherent and control the second unitary on its value. The allowed memory includes the system itself, the first setting and its record. The contacts need not be repetitions of one fixed device.

The simplest conservation hypothesis is that each $K_{st ab}$ commutes with each specified Hermitian charge, with neutral pointers. The charges need not commute with each other. We grant access to every unitary preserving the charges and an initially ready level on each pointer. This is an explicit statement of the candidate mechanism. It already uses an order. The test on the data does not.

## The criterion

Form the effect
$$
 E_{sta}=\sum_b K_{st ab}^\dagger K_{st ab}.
$$
**A first is possible exactly when $E_{sta}$ is independent of $t$ at each $s,a$.** For B first, exchange the settings and labels and sum over $a$. In particular, both tests pass for a single pair of settings.

For necessity, let $M_{sa}$ be the first branch and $N_{stab}$ the conditional second branch. Completeness of the second device implies
$$
 \sum_b (N_{stab}M_{sa})^\dagger N_{stab}M_{sa}=M_{sa}^\dagger M_{sa}.
$$
For sufficiency, use $M_{sa}=\sqrt{E_{sta}}$, which is independent of $t$. It gives a complete first instrument. For each $s,t,a$, compare two maps into the system with pointer B attached.
$$
 \psi\longmapsto M_{sa}\psi\otimes |{\rm ready}\rangle,
 \qquad
 \psi\longmapsto\sum_b K_{st ab}\psi\otimes|b\rangle .
$$
Their Gram matrices are equal. Both intertwine all specified charges. The partial isometry sending the first map to the second extends to a conserving unitary **on the whole space**. The same argument builds the first device. The proof uses a generalized inverse on the support and an extension in the commutant. No extra pointer label is needed in the neutral case, even at rank deficiency.

The formal one-direction theorem also allows a charge $C_{st a i b}$ on output label $b$ for each input charge $H_i$. It requires $C_{st a i b}K_{st ab}=K_{st ab}H_i$ and one ready label carrying $H_i$ for every $s,t,a,i$. A branch-dependent energy transfer can be balanced by the pointer this way. Interchanging the two directions under identical conservation rules is proved for the neutral case.

When both directions work, they give the same map
$$
 \psi\longmapsto\sum_{a,b}K_{st ab}\psi\otimes|a,b\rangle
$$
after lining up the output labels. Every test on these outputs agrees, even with a spectator entangled with the input. This equality concerns the specified ports. It need not survive inspecting the interactions, exposing intermediate systems or insisting on the same independently known devices at the two contacts.

## What can be tested from inside?

For dimension $n>0$, use the normalized entangled state $|\Phi\rangle=\sum_i |i,i\rangle/\sqrt n$ with the opposite transposed charges on the reference. A reference effect $R^{\mathsf T}$ and a first-label effect $E$ have joint probability $\operatorname{tr}(RE)/n$. For $X=E_{sta}$ and $Y=E_{st'a}$ one only needs the two reference questions $X^{\mathsf T},Y^{\mathsf T}$. The difference between their changes is
$$
 \frac{\operatorname{tr}(X^2-XY-YX+Y^2)}{n}=\frac{\|X-Y\|_{\rm HS}^2}{n}.
$$
All of these tests can use **one fixed reference measurement** with effects $E_{sta}^{\mathsf T}/(|S|\,|T|)$ indexed by every proposed $(s,t,a)$. They sum to identity. It is designed from the calibrated family. Equality of the joint probabilities at all its labels, as $t$ varies with $s,a$ fixed, is exactly the order criterion. Reading just the untagged marginal $\operatorname{tr}(E_{sta})/n$ can miss a difference.

There is no need to start the mathematical test with a series of preparations. For any setting amplitudes $v_{st}$ of squared length one, put
$$
 |\Omega\rangle=
 \sum_{s,t,a,b} v_{st}
 \left(K_{st ab}\otimes I\right)|\Phi\rangle\otimes |s,t,a,b\rangle .
$$
This one vector is normalized and in the joint zero sector of the balanced charges. The setting probabilities are $|v_{st}|^2$. The untouched reference has product statistics with the settings. The joint readouts commute with the charges. If all settings have nonzero weight, the conditional probabilities in this state give the exact same test. One can choose product amplitudes for independent setting distributions.

This construction specifies a state from a given table. It assumes neither an initial instant nor a transition in the stationary reading of the formula. It also does not derive the table, free interventions, or the physical availability of the devices. A joint setting label in $|\Omega\rangle$ does not prove the resident could separately choose either setting. A restriction on what may depend on a choice is doing essential work.

## Four worlds with the same visible record statistics

Let the system be two fair bits $i,j$, copied to a reference in the basis of the entangled state. For flags $x,y\in\{0,1\}$ assign
$$
 a=i\mathbin{\mathrm{xor}}(x\,t),\qquad b=j\mathbin{\mathrm{xor}}(y\,s).
$$
For each setting and outcome, $K$ is the projector onto the unique corresponding input pair. These matrices conserve every diagonal charge. For each $s,t$ the distribution of $(a,b)$ is uniform in all four worlds.

| $x$ | $y$ | Compatible two-contact mechanisms |
|---|---|---|
| 0 | 0 | Both orders |
| 0 | 1 | A first only |
| 1 | 0 | B first only |
| 1 | 1 | Neither order |

The reference exposes which bit has been relabeled. The last row is already described by two classical equations given both settings. It gives no evidence by itself for an indefinite causal order. The middle rows show why a uniquely compatible sequence can coexist with a static explanation.

## Evidence and precedent

Sequential realizations of measurements and instruments have a substantial history. The construction here uses classical settings, exact branch amplitudes, specified conservation laws and a reference test. It does not address all quantum networks with arbitrary open input ports. See [Andersson and Oi, Eqs. 3–4](https://arxiv.org/pdf/0712.2665v1#page=2), [Sau and Sedlák, sequential realization of instruments](https://arxiv.org/abs/2512.14588v2), [Leppäjärvi and Sedlák, instrument post-processing](https://arxiv.org/abs/2010.15816) and [Chiribella, D’Ariano and Perinotti, Theorem 3](https://arxiv.org/pdf/0904.4483v2#page=7).

* [Conserving extension](formal/OrderIntertwine.lean), [stacked matrices](formal/OrderStack.lean), [charges](formal/OrderCharge.lean), [pointer](formal/OrderPointer.lean), [factorization](formal/OrderFactor.lean), [criterion](formal/OrderPair.lean) and [unitary circuits](formal/OrderCircuit.lean).
* [Reference probabilities](formal/OrderProbe.lean), [one measurement](formal/OrderLabels.lean), [observable criterion](formal/OrderVisible.lean) and [both directions](formal/OrderEither.lean).
* [Stationary records](formal/OrderArchive.lean), [output questions](formal/OrderSlice.lean), [Born rule](formal/OrderBorn.lean), [pure state](formal/OrderProgram.lean), [setting independence](formal/OrderStatic.lean) and [resident’s test](formal/OrderResident.lean).
* [Uniform example](formal/OrderUniform.lean), [four possibilities](formal/OrderCases.lean), [coherent control](formal/OrderCoherent.lean), [exact map equality](formal/OrderAlternatives.lean) and [independent numerical checks](checks/record_order.py). The physical interpretation of the cases and the distinction between conditioning and intervention are written arguments.
