# Give the observer the entire clock

**Can a lab make a real switch change in the same stationary system if it controls the clock, every record and every switch, but cannot touch the system the clock is tracking?** In the [three-position model](README.md), even a lab with that much power can pass the stationary-state check at most **two times in three**. If it must also leave the clock's position probabilities unchanged, the ceiling falls to **five in nine**. Both bounds are attainable.

This result removes the least-disturbance premise in the other test. It needs a definite input sector and an independent quantum input. The ability to act on the clock is granted for the purpose of an upper bound. No clock ticks have to be put in chronological order.

## 1. The task and its limits

Call the untouched carrier $S$ and everything the lab can access $A$. In the graph model let all switches be off. The input to any proposed edit is $|\xi\rangle_A|\phi\rangle_S$, where $|\xi\rangle$ contains the coherent clock amplitudes, switches and any encoded reading. Equation (1) of the [graph study](README.md) forces this product for the all-off sector. The input carrier can be arbitrary and unknown. No arbitrary product-state assumption about the other settings is needed.

Choose one switch and ask for membership in the ground space with just that switch on, for the **same Hamiltonian**. Call the orthogonal projector onto this target $P_0=VV^\dagger$. No condition is placed on which logical state in the target space the device should produce. It may even destroy the input information. Every outcome counts. The hypothetical lab may use any channel acting on $A$ and any private environment independent of the input. It has no operation on $S$. If an interaction with $S$ is invoked, that is an additional resource.

The all-off assignment is a test state where no carrier rotation is encoded. It is not declared a first moment. If a switch is usable for every assignment it must in particular work there. We compare possible input and output assignments as a criterion for a map. We do not claim that a stationary universe by itself makes this map available.

## 2. A general bound for a two-level carrier

The argument also covers any target of the form

$$
V\phi=\sum_v\sqrt{\pi_v}\,|a_v\rangle_A T_v\phi,
$$

where the $a_v$ are orthonormal, the weights positive with sum one and the $T_v$ two-by-two unitary matrices with determinant one. Position-dependent scalar phases can be absorbed into the $a_v$. For (8) of the graph study the record is included in $a_v$, which are orthogonal because the actual positions are distinct. Define

$$
G=\tfrac12\operatorname{tr}_S(P_0), \qquad
G_{vw}=\sqrt{\pi_v\pi_w}\,\tfrac12\operatorname{tr}(T_v T_w^\dagger),
\qquad \lambda=\lambda_{\max}(G).
$$

$G$ is a density matrix on the apparatus, real in this basis. It is the Gram matrix of the four real coefficients of the rotations, multiplied by the square roots of the weights.

**Theorem.** The largest guaranteed probability of target membership over all operations on $A$ and worst-case carrier inputs is $\lambda$. The same value holds on half of a maximally entangled pair with untouched reference. If $\lambda<1$, no operation on $A$ can perform an exact stationary switch even with unlimited private memory.

**Upper bound.** Test the completely mixed carrier, equivalently half a maximally entangled pair. The output marginal on $AS$ is $\sigma_A\otimes I_S/2$ for some $\sigma_A$. Target probability is $\operatorname{tr}(G\sigma_A)\le\lambda$. Some pure input in any decomposition of $I/2$ must do at least as poorly.

**Attainment.** Prepare $A$ in a real unit top eigenvector $u$ of $G$. The returned two-by-two amplitude $B=V^\dagger(|u\rangle\otimes I)$ is a real linear combination of determinant-one qubit unitaries. Every such matrix has the form $b_0 I+i\,\mathbf b\cdot\boldsymbol\sigma$ for real coefficients, and therefore $B^\dagger B$ is scalar. Its half trace is $\lambda$. Every input passes with exactly that probability, even with an untouched reference. Preparing $u$ on the fixed apparatus input can be done unitarily. It may require global access to the apparatus. No projection onto successful outputs is part of the device.

The upper bound holds in any dimension with $1/2$ replaced by $1/d$. The uniform-input attainment argument uses the special real linear structure in dimension two. For a strictly local device exact success would require $\lambda=1$. This demands rank one of the Gram matrix, so all supported rotations are proportional. They would leave no relative carrier change to implement.

## 3. How far is every successful edit from a clock-only device?

There is an independent, operational meaning for the square root of the unavoidable failure probability. Compare complete channels on all inputs, allowing an arbitrary untouched reference. Measure their distance by the largest trace distance between the output states for the same joint input. This is half the diamond norm of their difference. Here the apparatus input is fixed. Compare:

- Any channel with every output in the target stationary space.
- Any channel acting on the entire apparatus and leaving the carrier untouched.

**The minimum distance between these classes is exactly $\sqrt{1-\lambda}$.** This is a distinction between channels. It is not a minimum interaction energy or a propagation speed.

For the lower bound use the maximally entangled input $|\Phi\rangle_{SR}$. Write $P=P_0\otimes I_R$ and $Q=I_A\otimes|\Phi\rangle\langle\Phi|$. Every successful output lives in $P$ and every apparatus-only output lives in $Q$. Compression $QPQ$ on $Q$ equals $G$. Thus $\|PQ\|^2=\lambda$.

Here is a proof that works for mixed outputs and arbitrary discarded ancillary systems. Let $D=P-Q$ and $W=\operatorname{sign} D$, with value zero on its kernel. Direct multiplication gives $PD^2=D^2P=P-PQP$ and $PDP=P-PQP$. Thus the compression $PWP$ equals the positive square root of $P-PQP$ on $P$, using $W=D|D|^{-1}$ on the nonzero support. By exchanging $P,Q$, $QWQ$ is minus the square root of $Q-QPQ$. Their expectations on the two subspaces are respectively at least $\sqrt{1-\lambda}$ and at most $-\sqrt{1-\lambda}$. The effect $(I+W)/2$ distinguishes every such pair with probability difference at least $\sqrt{1-\lambda}$.

For the upper bound take the maximizing device $|u\rangle\otimes I$ from §2. Write $B=\sqrt\lambda\,L$ with $L$ unitary. The exact stationary isometry $VL$ has overlap $\sqrt\lambda\, I$ with that device. On every pure input, including any reference, the two output vectors have trace distance exactly $\sqrt{1-\lambda}$. Convexity gives the upper bound on mixed inputs. In a graph the stationary isometry extends to an energy-preserving toggle by (3) of the main note.

If an actual device is within distance $\delta$ of an apparatus-only channel and passes the membership test with probability at least $1-\epsilon$ on the entangled input, then

$$
\delta+\sqrt\epsilon\ \ge\ \sqrt{1-\lambda}.
$$

Project its output onto the target and normalize for a mathematical comparison. A purification has overlap at least $\sqrt{1-\epsilon}$ with its normalized projection. Partial trace cannot increase trace distance. Apply the triangle inequality and the preceding mixed-state bound. No physical filtering is needed for this inference.

## 4. A single bridge and the price of changing the clock

Let the heavier component of the cut carry probability $p\ge1/2$. Use a calculation frame in that component. The target is

$$
V\phi=\sqrt p\,|h\rangle\phi+\sqrt{1-p}\,|l\rangle J\phi
$$

where the two normalized apparatus states have disjoint positions and $J$ is traceless and anti-Hermitian with $J^\dagger J=I$. Thus $G=p|h\rangle\langle h|+(1-p)|l\rangle\langle l|$ and $\lambda=p$. If $r$ denotes the probability assigned to the heavier component by the device, the mixed-input membership probability is at most $pr+(1-p)(1-r)$, even if weight is wasted in other setting sectors.

Suppose the distribution over positions can change by total variation at most $t$. Then $r\le p+t$, and the optimal guaranteed success probability is exactly

$$
\boxed{p^2+(1-p)^2+(2p-1)\min(t,1-p).}
$$

For attainment use $r=p+\min(t,1-p)$ and prepare $\sqrt r\,|h\rangle+\sqrt{1-r}\,|l\rangle$ on the apparatus. The target amplitude is a real combination of $I,J^\dagger$, so the computed probability holds uniformly. The positions change by exactly $r-p$. At $t=0$ the bare switch itself attains this optimum. Merely allowing the observer to read or rearrange the rest of the clock without changing its position probabilities gives **no improvement over flipping the bit alone**.

In the unrestricted case choose a common vertex on all heavier sides, as proved in [§3](README.md). The exact commuting toggles preserving the carrier there simultaneously attain the minimum distance to apparatus-only devices for every single switch **on the all-off input sector**. The apparatus-only comparison devices can also be made commuting if desired. For each program string choose a unitary on the nonswitch apparatus, identity for the all-off string and sending the original clock state to the appropriate heavier-side state for each single-on string. Conjugate all bare switch flips by this same block-diagonal unitary. These comparison devices do not preserve the stationary sector.

| One of two switches on three uniform positions | Guaranteed success | Unavoidable failure |
|---|---:|---:|
| Clock distribution unchanged | $5/9$ | $4/9$ |
| Clock may change arbitrarily | $2/3$ | $1/3$ |
| Access to a suitable joint apparatus and carrier transformation | $1$ | $0$ |

The minimum channel distance for the middle row relative to an exact edit is $1/\sqrt3$. The same result holds with any number of internal dial copies already included in the code. No copy changes the two weights or the orthogonality of the two position sectors.

## 5. What the bound establishes

This closes a loophole in a simple disjoint-marginal argument. The lab may touch the very clock used to define the relationship being tested. The carrier alone can have the same mixed marginal in the two setting sectors. It is preservation of correlations with a reference, and membership in the full stationary solution, that detect the missing physical reach.

If a lab has access to a joint interaction with the carrier, the premise fails. An overlap of physical degrees of freedom, a different zero space, a source that lacks the independent input, or a weaker test on known carrier states can also matter. This result does not prohibit internal choices in every possible stationary theory.

[Reach.lean](Reach.lean) verifies the single-cut population optimization, the normalized amplitude ceiling, the projection compression identity and scalar spectral bound. [check.py](check.py) tests rational error budgets and the common heavier-side selection on finite trees. The general qubit realization, operator calculus and channel-distance argument are written proofs.
