# Can any reversible device selected by the data make a change?

[Study 26](README.md) · [The finite symmetry criterion](ControlSymmetry.md) · [Allowed and executable operations](MixControl.md)

**Two rounds of linear equations answer the question.** Work on a finite complex space of positive dimension. Keep three inputs separate.

* $D$ lists the matrices specifying the situation. Each has an identified role. Symmetries of this list cannot tell proposed devices apart.
* $H$ lists the charges that a candidate device must conserve. These may also be in $D$.
* $M$ is the state to be changed. Include it in $D$ if the choice can use it.

A candidate is a unitary whose channel can belong to a finite set respecting the symmetries of $D$. We test existence. Devices can meet these conditions and still require unavailable interactions.

## The test

Write $C(S)$ for the space of all complex matrices commuting with every member of $S$. Add adjoints to each list, denoted $D^*,H^*$ here. Calculate

$$
 S=C(D^*), \qquad T=C(S\cup H^*).
$$

For finite lists solve $XA-AX=0$ for each specified $A$, taking a basis of the first solution space as input to the second. No search through unitaries is needed.

| Question | Necessary and sufficient test |
| --- | --- |
| Can the channel of a given unitary $U$ be a candidate conserving $H$? | $U\in T$ |
| Can some candidate change $M$? | $XM\ne MX$ for some basis member $X$ of $T$ |
| Can some candidate take a nonzero amplitude from subspace $P$ to subspace $Q$? | $QXP\ne0$ for some basis member, using the two projections |
| Can a candidate violate a specified homogeneous linear identity on the matrix? | The identity fails somewhere on $T$ |

The statement about transitions is about an amplitude between specified subspaces. A statement about a whole state uses the second row. An exchange within a uniformly occupied subspace can pass the third row while leaving the state unchanged.

## Why linear equations suffice

A unitary commutes with a list exactly when it commutes with the list and its adjoints. Within any commutant of a set closed under adjoints, the unitaries span the space. Here is the construction.

For Hermitian $A$ in the space choose $r>\|A\|$ positive. On each spectral value $x$, put

$$
 u(x)=\frac{x}{r}+\mathrm i\sqrt{1-(x/r)^2}.
$$

Then $U=u(A)$ is unitary and still commutes with every required matrix. We have $A=r(U+U^\dagger)/2$. Split a general matrix into its two Hermitian parts. This gives at most four unitaries to test when a linear identity fails. One of them must also violate it. In Lean the radius uses $\|A\|\,\|I\|+1$.

By the [channel theorem](ControlSymmetry.md), the implementing unitary must commute with the unitary symmetries of $D$. Those symmetries span $S$, giving exactly the second round of equations. Apply the span argument again to $T$ to prove the three existence tests.

The use of commutants to identify accessible matrix algebras has precedents, including [Zanardi on noiseless subsystems](https://arxiv.org/pdf/quant-ph/9910016#page=3). The test here fixes the information available for selection separately from the physical conservation laws. It makes no assumption of switching Hamiltonians on and off.

## When only one extra observable is needed

If every supplied matrix commutes with all charges and their adjoints, a reversible change of a Hermitian $M$ is possible **exactly when** some supplied matrix fails to commute with $M$. In one direction that matrix belongs to $T$. In the other direction $M$ itself belongs to $S$ and commutes with all of $T$.

There is an important exception to using that shortcut. Separate terms describing the system may themselves fail to conserve total energy.

## Two forbidden couplings can specify a legal move

Use three basis levels with

$$
 H=\operatorname{diag}(0,0,1), \qquad M=\operatorname{diag}(3,2,1)/6 .
$$

They commute. Let $A$ connect only levels $0,2$ with entries one in both directions, and let $B$ connect only $1,2$. Neither is a conserving control. Hold $H,M$ fixed among the data.

| Additional data | Complex dimension of $T$ | Can a selected unitary change $M$ while conserving $H$? |
| --- | ---: | --- |
| None | 3 | No |
| $A$ alone | 3 | No |
| $B$ alone | 3 | No |
| Both | 5 | Yes |

With both supplied, $V=AB+BA+H$ exchanges $0,1$ and fixes $2$. It conserves $H$ and moves the occupations to $(2,3,1)/6$. The products in this formula are static matrix calculations. The calculation assumes no ability to apply $A$ or $B$, or even to implement $V$. The same tests still accept the identity. The data have specified a possible change without forcing an occurrence.

## Evidence

* [Circle construction](formal/LinearCircle.lean), [real part](formal/LinearReal.lean), [linear commutants](formal/LinearCentral.lean), [spanning argument](formal/LinearSpan.lean), [selection theorem](formal/LinearOptions.lean), [state and amplitude tests](formal/LinearMove.lean).
* [Exact arithmetic examples](checks/linear_options.py) compute both nullspaces for the three-level case, duplicate sectors and a complex phase example. The use of bases to solve linear systems and the table are separate from the general Lean proof.
