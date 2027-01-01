# The number of readings in a connected device

[Study 26](README.md) · [Control test](MixControl.md) · [Fixed total charge](RelativeSpace.md)

Suppose one fixed device $U$, its inverse and independent phases on the basis are available. Draw an arrow $i\to j$ when $U_{ji}\ne0$. Assume the graph is connected when arrows are ignored.

**Count each arrow traversed along its direction as $+1$ and against it as $-1$. The smallest positive count of any closed walk is the number of readings on the finest predictable clock.** The base point is immaterial. A count of one means the controls generate every unitary and the reading is constant. The integer counts entries in a static matrix relation.

## Proof

Let $x(i)$ be the [class of label $i$](MixControl.md) and let $\sigma$ be the permutation induced by $U$. The following equivalence is useful even on disconnected graphs.

$$
 \text{There exists a walk }i\leadsto j\text{ of signed count }n
 \quad\Longleftrightarrow\quad
 \sigma^n x(i)=x(j).
$$

Each arrow shifts the class by $\sigma$. Conversely, the class mergers in the [construction](formal/MixRelation.lean) have zero-count witnesses. The elementary merge takes a zero-count walk, prepends an edge backwards and appends one forwards, or reverses both choices. Symmetry and transitivity reverse or concatenate the witnesses. Each row and column of $U$ has at least one nonzero entry, so from $i$ one can walk any specified signed count. If the resulting class is that of $j$, finish with a zero-count walk.

Connectedness makes $\sigma$ a single cycle. Write $d$ for its number of classes. Thus the possible counts of closed walks at every vertex are exactly $d\mathbb Z$. The trace of a class projection is unchanged as $U$ carries it onto the next one. All $d$ classes have the same dimension. In particular $d$ divides the total dimension.

* A cyclic permutation of $N$ basis states has $d=N$. A device can also send a whole subspace into the next one while mixing its internal coordinates.
* A single nonzero diagonal entry forces $d=1$ on connected support.
* A Hermitian unitary has $d=1$ or $2$, since every edge is paired with its reverse.

Compare [Carbone and Jenčová](https://arxiv.org/abs/1905.00857) for cyclic resolutions of quantum channels. Our integer belongs to the specified controls and the chosen device. It need not equal the period of the unconstrained unitary matrix as an operator. All choices of starting label on the cycle and a reversal using $U^\dagger$ remain possible.

## What changes when the resident gains a new control?

For a Hermitian unitary $U$ consider its particular square root

$$
 V=\frac{1+\mathrm i}{2}I+\frac{1-\mathrm i}{2}U.
$$

It is unitary, $V^2=U$, and every diagonal entry of $V$ is nonzero. Its off-diagonal support agrees with that of $U$. The classes for $V$ are precisely the connected components for $U$. Taking this root as available supplies every unitary inside a connected component. Any charge commuting with $U$ also commutes with $V$. Having a physical implementation of $U$ need not supply its root.

For **any** $U$ add a two-level flag. Allow independent phases on the joint basis, a fixed coin $I+(\mathrm i-1)|+\rangle\langle+|$ on the flag, and the controlled matrix

$$
 |0\rangle\langle0|\otimes I + |1\rangle\langle1|\otimes U.
$$

The coin joins the two flag labels at each $i$. Applying the controlled device to the resulting pair joins the idle $i$ to every active $j$ with $U_{ji}\ne0$. So the classes are exactly the connected components of the original graph with both flag values included. On connected support **all** joint unitaries become available. No nonconstant predictable reading survives on the whole controlled system. The original subroutine with a fixed flag still has its original behavior. Coherent control is extra input, as emphasized in a different setting by [Araújo and colleagues](https://arxiv.org/abs/1309.7976).

For example a flip on one bit generates a perfect two-reading cycle with the supplied phases. Its indicated square root gives full one-bit control. A coherent option to flip or stay, with the coin and phases, gives full two-bit control. Take the Hamiltonian constant on the occupied sector and the state uniform there. Neither changes between the two one-bit cases. The difference is in the accessible operations.

## Realization in a stationary sector

These alternatives need no net change of energy. Use the [paired encoding](RelativeSpace.md) $T|i\rangle=|c(i),i\rangle$ with matched charges $e_i=f_{c(i)}$ and total charge $H_{li}=e_i-f_l$. This also works for a logical label including a flag. Let the resident use only

1. phases on the data alone,
2. the joint extensions $TUT^\dagger+I-TT^\dagger$ of the supplied devices and inverses,
3. finite products of these.

The resulting physical words commute with $H$. Their exact actions on the sector are the logical words in the control test, in both directions. The local phases may also act outside the sector, which does not change the equivalence. No other couplings have been included. Nothing in $H$ compels a resident to operate the device. The direction of a matrix column used as input is part of specifying the experiment.

## Evidence

* [Signed walks](formal/MixWalk.lean), [cycles and control](formal/MixPeriod.lean), [period and dimensions](formal/MixSize.lean).
* [Hermitian devices and square roots](formal/MixReflection.lean), [root control criterion](formal/MixRoot.lean), [flag and coin](formal/MixSwitch.lean), [switch criterion](formal/MixConnect.lean).
* [Physical gates](formal/MixSector.lean), [exact restriction and lift](formal/MixAccess.lean), [numerical examples](checks/mix_cycle.py).
