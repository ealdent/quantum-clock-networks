# Can one device make every specified transfer?

[Study 26](README.md) · [Linear selection](LinearMove.md) · [Distinguished labels](BasisLinks.md)

Suppose a proposed operation is described by a finite list of input vectors and the required output for each one. **One more system of linear equations decides whether a single candidate unitary can do the whole job.** The answer need not be the same as for separate transfers.

Use finite complex matrices in positive dimension. Keep the data $D$, the charges $H$, and the proposed transfers separate. A candidate conserves every charge and its channel can occur in a finite menu invariant under every unitary symmetry of $D$. If these transfers are themselves allowed to break symmetries, specify the extra data in $D$.

## Test the matrices that have to stay fixed

1. [Compute](LinearMove.md) $S$ as the commutant of $D$ and its adjoints. Compute $T$ as the commutant of $S$, the charges and their adjoints. The candidates are the unitary members of $T$.
2. Compute $B=T'$, the matrices commuting with every element of $T$. These are exactly the matrices left unchanged by all candidate channels. For finite input lists each round needs only a basis of the preceding space.
3. Write the proposed inputs as columns of $M$ and the corresponding outputs as columns of $N$. For each basis member $A$ of $B$ compare
$$
                         M^\dagger A M=N^\dagger A N .
$$

**One candidate $U$ with $UM=N$ exists exactly when every comparison passes.** A Hermitian spanning list works too. The diagonal comparisons include ordinary expectation values for normalized states. The other entries test coherence between different inputs. It is necessary to include the identity in the span. It checks normalization and ordinary inner products.

This is an exact vector prescription, including relative phases. Equality up to one phase per vector would allow rephasing the columns of $N$ before testing. One-column feasibility is unaffected. A physical device test on independently supplied rays need not impose the same conditions as a test on coherent superpositions.

## Can the device also undo the change?

Add the comparisons
$$
                         M^\dagger A N=N^\dagger A M
$$
for the same list. Passing both tests is equivalent to the existence of a candidate with $UM=N$ and **$U^2=I$**. Even if one asks only for $UM=N$ and $UN=M$, a candidate satisfying those equations can be replaced by an involution on the entire space. A separate inverse device always exists for a possible transfer.

For example, suppose all unitaries on three levels are candidates. Ask to send $e_0$ to $e_1$ and $e_1$ to $e_2$. A three-cycle works. An involution would have to send $e_1$ to $e_0$ as well. The second comparison already fails for $A=I$.

## Why the listed charges alone can miss a prohibition

Take two qubits. Supply $X,Z$ on each as identified data and require conservation of $X,Z$ on just the first. These Pauli operators do not commute with each other. The candidates are $I\otimes V$. Consider the two first-qubit states $(|0\rangle\pm i|1\rangle)/\sqrt{2}$, with the same second qubit in both proposals. The means of both listed charges are zero for either state. Their product distinguishes the states and belongs to $B$. The requested transfer fails.

With the same charges the transfer from $(|00\rangle+|11\rangle)/\sqrt{2}$ to $(|01\rangle+|10\rangle)/\sqrt{2}$ succeeds. It fixes $V=X$ because it specifies the images of both columns of $V$.

## Construction from the static matrices

Let $\widehat M$ concatenate the lists $AM$ over a basis of $B$. Build $\widehat N$ in the same way. Since $A^\dagger C$ is in $B$ whenever $A,C$ are, the first comparisons give equal ordinary Gram matrices of the two enlarged lists. Write $G=\widehat M^\dagger\widehat M$ and take $G^+$ by reciprocating nonzero eigenvalues and leaving zero alone. Then
$$
 V=\widehat N G^+\widehat M^\dagger
$$
maps the enlarged inputs to the enlarged outputs isometrically and vanishes on the orthogonal complement of their input span. Its adjoint reverses the assignment. It commutes with each required matrix and its adjoint. Indeed, the enlarged spans are invariant under $B$, and the assignment maps $AM$ to $AN$ for **every** $A\in B$. The required matrices lie in $B$. Thus $V$ lies in $T$.

Here is an explicit completion within $T$. Set $E=I-V^\dagger V$ and $F=I-VV^\dagger$. Choose any scalar $z$ on the unit circle outside the finite spectrum of $V^\dagger$. Put
$$
 W=(zI-V^\dagger)^{-1}E,\qquad U=V+FW .
$$
In $zW=E+V^\dagger W$ the two terms on the right have orthogonal ranges. Squaring gives $W^\dagger F W=E$, so the extra term fills precisely the missing input space. Its image is orthogonal to that of $V$. Everything commutes with the required matrices, and a square isometry is unitary. Choosing a phase for an inverse matrix involves no elapsed time.

When the second comparisons pass, the enlarged sums are orthogonal to the enlarged differences. Let $P$ project onto the span of the differences. As above $P$ belongs to $T$. The reflection $I-2P$ fixes every sum and negates every difference, giving the requested exchange.

## Interpretation and prior work

The pure-state symmetry criterion has a direct precedent in [Marvian and Spekkens, Theorem 11 and Lemma 13](https://arxiv.org/pdf/1104.0018#page=13). They compare group characteristic functions and use Gram matrices to characterize unitary equivalence. A single vector with a list index kept as a spectator also packages the simultaneous problem. No priority claim is intended. The proofs here start from separate selection and conservation data, include the unitary completion and identify when one device can work both ways.

The requested targets are additional information. This result does not explain why those targets should be selected, whether the interactions to implement the device are present, or why the device runs. All the tests also accept the prescription $N=M$.

## Evidence

* [Common-unitary theorem](formal/OrbitTheorem.lean), [fixed matrices and finite basis](formal/OrbitInvariant.lean), [involution theorem](formal/OrbitExchange.lean).
* [Phase choice](formal/OrbitInverse.lean), [defects](formal/OrbitDefect.lean), [filling the complement](formal/OrbitFill.lean), [unitary extension](formal/OrbitExtend.lean).
* [Generalized inverse](formal/OrbitGeneralized.lean), [equal Gram matrices](formal/OrbitGram.lean), [commutation on two spans](formal/OrbitCommute.lean), [basis expansion](formal/OrbitExpand.lean), [respecting the specified tests](formal/OrbitSymmetry.lean), [projection](formal/OrbitProjection.lean), [reflection](formal/OrbitReflection.lean).
* [Exact arithmetic checks](checks/orbit_transfer.py) implement the construction using independent columns and test the examples. The general results are proved in Lean. The worked examples here are separate calculations.
