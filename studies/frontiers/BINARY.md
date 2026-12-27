# Where is the record, and can we read it without disturbing the clock?

Consider one bit. When a clock shows label 0 or 1, the rest of the device has one of two orthogonal states. A reader controls the memory. Everything else outside the clock counts as the exterior, including any system that purifies a mixed state.

The exterior may look identical under both labels. Does this put the bit in memory? **Two labels alone cannot tell us.** The distinction can reside entirely in correlations. Two more labels that test different relative phases can settle the question. A separate calculation then asks how much disturbance a readable report must cause.

[Try changing the accuracy](../../explainer/index.html#case/clock-record-time/3) · [Original derivation](../../explainer/index.html#note/clock-record-time/Record.md) · [Check the matched controls](../../explainer/index.html#case/clock-record-time/4).

## Why we need a phase test

Take the states $(|00\rangle+|11\rangle)/\sqrt2$ and $i(|00\rangle-|11\rangle)/\sqrt2$ of memory and exterior. They are orthogonal. Each side separately sees the completely mixed qubit in both. Even the normalized sum gives the same two reductions. Multiply the second state by $i$ before adding it, however, and the result has only the $|11\rangle$ component. A fourth label can expose what the first three missed. [Counterexample in Lean](../../explainer/index.html#proof/MemoryRecord.three).

Now suppose the four normalized conditional vectors are exactly

$$
 u,\quad v,\quad (u+v)/\sqrt2,\quad (u+iv)/\sqrt2,\qquad \langle u,v\rangle=0 .
$$

The relative phases matter. Suppose further that **the entire exterior** has the same state for all four. Put the amplitudes of $u,v$ into matrices $U,V$ with memory rows and exterior columns. The transposes of the exterior states are $U^\dagger U,V^\dagger V$. Subtract the appropriate diagonal contributions for the two superpositions. For $D=U^\dagger V$ this gives

$$
 D+D^\dagger=0,\qquad i(D-D^\dagger)=0 .
$$

So every column of $U$ is orthogonal to every column of $V$. The projection onto the first column space distinguishes the bit perfectly on the memory alone. If the common exterior rank is $r$, the memory has dimension at least $2r$. If the calibration identities hold for every superposition in a linear code, apply them to $x+y$ and $x+iy$ to separate the cross terms for different inputs. One fixed decoder then works without knowing the input.

[Cancellation](../../explainer/index.html#proof/MemoryRecord.cross) · [Actual projection](../../explainer/index.html#proof/MemoryRecord.decoder) · [Dimension](../../explainer/index.html#proof/MemoryRecord.size) · [Polarization](../../explainer/index.html#proof/MemoryRecord.between) · [Single decoder](../../explainer/index.html#proof/MemoryRecord.universal).

The four-vector geometry already appears in [Buscemi, Chiribella and D’Ariano, Eq. 9](https://arxiv.org/pdf/quant-ph/0504195#page=3) in work on decoherence and random-unitary representations. The calculation here asks where a distinction can be read. The checked example with a missing test concerns this calibration. The argument for *arbitrary* three-label Gram matrices and the approximate fidelity estimate remain in the written study.

## How much can the reader restore?

Now fix **all four probabilities at one quarter**, and require the *same complete clock state* on every normalized vector in a chosen allowed space $P$. The reader has access to the material outside the clock. It gives a binary report on every trial and may use extra work systems and repairs. Two tests use separately prepared copies.

* On clock labels 0 and 1, how often is the corresponding bit reported incorrectly? Average the two conditional errors equally to get $e$.
* Over all four labels, ignoring the report, what fraction $L$ fails the projection onto $P$? This check preserves the phase information in the definition of $P$. It does not first measure a clock label.

For every input in that space the exact minimum is

$$
 L_{\min}(e)=\frac{7}{16}\big(1-2\sqrt{e(1-e)}\big).
$$

| Binary accuracy | Minimum failures of the return test |
|---|---|
| 50% | 0% |
| 90% | 17.5% |
| 99% | 35.0439% |
| 100% | 43.75% |

[Bound including work](../../explainer/index.html#proof/BinaryRecord.physical) · [Work preserves calibration](../../explainer/index.html#proof/BinaryRecord.full_work) · [All-input attainment](../../explainer/index.html#proof/BinaryRecord.sharp) · [Concrete two-dimensional device](../../explainer/index.html#proof/BinaryRecord.concrete).

### How the constant arises

Write a pure state as a matrix with four clock columns. In the Lean column convention the calibration matrix is

$$
 C=\frac12\begin{pmatrix}1&0&1/\sqrt2&1/\sqrt2\\0&1&1/\sqrt2&i/\sqrt2\end{pmatrix},
 \qquad G=CC^\dagger=\begin{pmatrix}1/2&(1-i)/8\\(1+i)/8&1/2\end{pmatrix}.
$$

The [fixed marginal](../../explainer/index.html#proof/BinaryRecord.factor) $A^\dagger A=C^\dagger C$ forces $A=VC$ with $V^\dagger V=I$. The first two columns determine $V$. One has $\operatorname{tr}G^2=9/16$ and $\det G=7/32$.

Stack all work coordinates in each report. Let $X_0,X_1$ be the two resulting column pairs after acting on $V$, with $F_z=X_z^\dagger X_z$ and $F_0+F_1=I$. Normalizing each nonzero returned component gives another encoded vector $Y_z C$. Its squared overlap with the branch is the probability of returning with that report. In general

$$
 |\operatorname{tr}(Y_z^\dagger X_zG)|^2\le
 \operatorname{tr}(G F_z G)+2\det(G)\sqrt{\det F_z}.
$$

To see it, diagonalize $(X_zG)^\dagger(X_zG)$, and rotate both column pairs by the same unitary. The trace stays fixed. Each column of the rotated $Y_z$ has norm one, so the absolute trace is at most the sum of square roots of the two eigenvalues. Squaring gives the displayed inequality. For individual errors $p,q$ the sum of the square roots of the two determinants of $F_z$ is bounded by $\sqrt{(1-p)q}+\sqrt{p(1-q)}\le 2\sqrt{e(1-e)}$. Add the two inequalities and subtract the acceptance from one.

[Projection step](../../explainer/index.html#proof/BinaryRecord.accepted) · [Two-column inequality](../../explainer/index.html#proof/BinaryRecord.overlap) · [Report bound](../../explainer/index.html#proof/BinaryRecord.cost_per_answer) · [Determinant estimate](../../explainer/index.html#proof/BinaryRecord.determinant_budget) · [Return bound](../../explainer/index.html#proof/BinaryRecord.departure).

### One measurement attains the bound

Set $a=\sqrt{1-e}$, $b=\sqrt e$, $r=(a+b)/2$ and $q=(b-a)/8$. For the first result use

$$
 K(a,b)=\frac1{\sqrt{r^2+2q^2}}
 \begin{pmatrix}r&(1-i)q\\-(1+i)q&r\end{pmatrix}
 \begin{pmatrix}a&0\\0&b\end{pmatrix}.
$$

For the other result use $K(b,a)$. The normalized first matrix is unitary even at zero error. Their effects add to the identity. Each squared overlap with the original input is $9/32+(7/16)ab$, so the two reports already achieve the maximum return just by counting the original ray.

To lift this measurement to the whole allowed space, use an orthonormal basis of inputs. Its material column pairs are mutually orthogonal by testing superpositions. They define an embedding of a bit times a logical input space. Apply the bit matrices on this span and complete one outcome by identity on unused dimensions. **The reader is fixed before the input is chosen.**

[Explicit bit measurement](../../explainer/index.html#proof/BinaryRecord.exact_bit) · [Orthogonal columns](../../explainer/index.html#proof/BinaryRecord.different) · [Embedding](../../explainer/index.html#proof/BinaryRecord.isometry) · [Action on every superposition](../../explainer/index.html#proof/BinaryRecord.action) · [Completion](../../explainer/index.html#proof/BinaryRecord.extend) · [One device](../../explainer/index.html#proof/BinaryRecord.realize).

The cost needs no assumption that the information is localized in one small memory. Its achieving measurement may require all the material. Local access, energy conservation during measurement, a self-triggered reader and stability under calibration errors need separate arguments. The [75% disturbance in the paired experiment](../../explainer/index.html#case/clock-record-time/2) concerns different states, different measurements and a different report. Neither fraction describes a failure of energy conservation or establishes that time passes.
