# Does a stationary state identify the operation?

[Study 26](README.md) · [Selection and conservation](LinearMove.md) · [Simultaneous vector transfer](OrbitTransfer.md)

**Even the exact density before and after a putative change generally leaves uncountably many devices.** There is a precise exception for the class below, and an equally precise test for which further experiments have a determined answer.

The words ‘input’ and ‘output’ name a proposed mapping between two columns of data. The mathematics is static. It neither derives those roles from a pair of snapshots nor assumes a succession of times.

## Two ways to specify the very same input

Let $T$ be the [candidate matrix algebra](LinearMove.md) from the static data $D$ and charges $H$. It contains the identity, is closed under sums, products and adjoints, and its unitary members are the candidates. Work in finite positive dimension. Suppose the density $\rho$ itself is in $D$ and commutes with every charge and its adjoint. Then $\rho\in T$.

Factor $\rho=MM^\dagger$. One can regard $M$ as the coefficients of a joint pure state with a reference, the rows labeling the system and the columns the reference. Compare two exact prescriptions for an actual candidate $U$.

| Information supplied | Number of candidate channels consistent with it |
| --- | --- |
| $\rho\mapsto U\rho U^\dagger$ | Uncountably many if any candidate channel differs from the identity |
| $M\mapsto UM$ with the reference kept | One if $\rho$ is invertible, a continuum if it is singular |

For the second row require a nonzero input as for any normalized density. If only the joint ray is known, the common output phase can be absorbed into the implementing unitary without changing its channel. The reference is additional physical information. A calculation using a purification does not give a resident access to it.

### Where the freedom lives

More generally, given a feasible [vector prescription](OrbitTransfer.md) $M\mapsto N$ with $M\ne0$, check the linear equations
$$
                       Z\in T,\qquad ZM=0 .
$$
The channel is uniquely specified exactly when the only solution is zero. Otherwise the enlarged span of the columns $AM$ for $A\in T'$ has a proper projection $P$ in $T$. It is the smallest projection in $T$ containing those columns. If $U$ works, so does
$$
                      U(P+z(I-P)),\qquad |z|=1 .
$$
Different phases yield different channels. A global phase would change the nonzero specified output vector. In Lean the proof gives an injection of the real unit interval into the answers.

If $MM^\dagger\in T$, its support projection belongs to $T$. Its complement is a nonzero solution whenever the density is singular. Conversely $ZM=0$ implies $ZMM^\dagger=0$, which forces $Z=0$ for an invertible density. If the density is outside $T$, even a vector failing to fill the system can fix a restricted device.

## Exact tables of mixed states

Suppose a whole list of Hermitian inputs $F_i$ and specified outputs $G_i$ is given. These can be density matrices or probes with other normalizations. There are three different questions.

### Is the table possible?

Solve the homogeneous linear equations $X\in T$, $XF_i=G_iX$ for all $i$. Some candidate fits every row **if and only if** the solution space contains an invertible matrix. A nonzero singular solution alone is insufficient. For a basis $X_1,\ldots,X_k$ this is a test of whether the determinant of $\sum_j t_j X_j$ is a nonzero polynomial. The polynomial observation uses the infinite scalar field. The Lean statement tests existence of a solution with nonzero determinant.

To see sufficiency, $X^\dagger X$ commutes with every $F_i$. Remove its positive square root on the right of $X$. The resulting unitary is in $T$ and still satisfies every row. For non-Hermitian probes include the corresponding adjoint equations.

### Is a prediction for another input forced?

Assume the table is feasible. Compute
$$
 R=T\cap\{F_i,F_i^\dagger\}' .
$$
Every solution is $UV$ where $U$ is one chosen solution and $V$ ranges over the unitaries of $R$. The output on an untried matrix $A$ is uniquely determined **exactly when $A$ commutes with $R$**. All other cases give uncountably many possible outputs. Indeed, those unitaries span $R$ and form a connected group. A continuous response into a metric space cannot take two distinct values on this group and only countably many values overall.

This test uses the input list and the allowed operations. The numerical outputs matter to feasibility and to the value of a prediction. Once the table fits, they drop out of the uniqueness test.

### Is the entire channel determined?

This happens precisely when $R$ consists of scalars. Otherwise there are uncountably many distinct channels. The unconstrained commutant criterion is familiar from [Reich, Gualdi and Koch, Sec. II](https://arxiv.org/pdf/1305.3222#page=2). Here the residual space also incorporates the static selection and conservation tests.

If the inputs themselves are mutually commuting Hermitian elements of $T$, each lies in $R$. Were $R$ only scalars, all the inputs would be scalar, and $R$ would equal $T$. Thus **even a whole commuting table of this kind identifies a channel only if the identity is the only candidate channel**. The first row of the opening table is the one-input case. The hypothesis that the probes lie in $T$ matters. A single coherent probe outside the algebra of diagonal devices can determine their relative phase on a qubit.

## The exact boundary of stationary calibration

Let $C=\operatorname{diag}(e)$ be the system energy in a chosen eigenbasis of dimension $n$. Assume $C\in T$, as when it is both supplied in $D$ and the only charge. Give any feasible table of stationary inputs $F_i$. Since $C$ commutes with each input and its adjoint, $C$ lies in $R$. **No such table can determine the output on a state with coherence across different energies.** There are uncountably many possible outputs on each such state.

Conversely, **two stationary inputs suffice for every stationary prediction** under the same unitary. They are
$$
 F_0=\operatorname{diag}(1,2,\ldots,n)\big/\sum_{j=1}^n j,\qquad
 (F_1)_{ij}=\frac{1}{n}\,\mathbf 1_{e_i=e_j}.
$$
Both are positive with trace one. The second is a rescaled Gram matrix of basis vectors marked by energy. Commuting with $F_0$ forces a matrix to be diagonal. Commuting with $F_1$ forces its entries to be constant within each energy block. Every stationary state commutes with every such matrix, so the prediction test passes. This direction works even without $C\in T$. No minimality claim is needed.

For a concrete case, levels with energies $(0,0,1)$ allow coherence between the first two levels. The second probe supplies that coherence. Exact outputs on both probes fix the result on any mixture or superposition within the first two levels. Under the stated hypothesis on $C$ they cannot fix the result on an equal superposition of the first and third levels. The two inputs require a choice of basis inside degenerate energy spaces. Their construction adapts the [two-input unitary characterization of Reich, Gualdi and Koch](https://arxiv.org/pdf/1305.3222#page=3) to block-diagonal probes.

## Limits

These tests assume the same reversible channel fits every input, with exact data. They give no statistical guarantee from finite measurements. The proof allows arbitrary Hermitian probes as algebraic tests. Available preparations, available readouts, the assignment of the two roles, and the actual occurrence of an interaction require separate arguments.

## Evidence

* [Support](formal/OrbitSupport.lean), [phase freedom](formal/OrbitFreedom.lean), [distinct channels](formal/OrbitDistinct.lean), [count test](formal/OrbitCount.lean), [full support](formal/OrbitFaithful.lean).
* [Square root](formal/OrbitSquareRoot.lean), [intertwining](formal/OrbitIntertwine.lean), [mixed table criterion](formal/OrbitMixed.lean), [coset](formal/OrbitRecord.lean), [prediction](formal/OrbitPredict.lean), [whole device](formal/OrbitDevices.lean), [commuting probes](formal/OrbitCommuting.lean), [stationary density and reference](formal/OrbitStationary.lean).
* [Stationary limitation](formal/CalibrateEnergy.lean), [first input](formal/CalibrateWeights.lean), [second input](formal/CalibrateBlocks.lean), [exact boundary](formal/CalibratePair.lean).
* [Exact checks](checks/orbit_mixed.py) include a singular solution space, a coherent qubit probe and a joint entangled input.
