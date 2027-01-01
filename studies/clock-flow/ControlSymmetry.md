# What conservation alone permits a clock to predict

[Study 26](README.md) · [Accuracy thresholds](ClockTolerance.md) · [Selecting a laboratory](StaticChoice.md)

Take any collection of finite matrices $D_k$ on one complex Hilbert space. They may fail to commute with one another. Consider

$$
 \mathcal G_D=\{U:U^\dagger U=UU^\dagger=I,\ UD_k=D_kU\ \text{for every }k\}.
$$

There are two separate uses of this group.

* **As physical controls.** Suppose preserving the listed quantities is the only condition on a reversible operation. Take any fixed mixed input and any fixed finite quantum measurement. If one allowed operation gives a strict majority to outcome $i$ and another gives a strict majority to $j\ne i$, some allowed operation gives **no** outcome a strict majority. Thus an always predictable majority cannot advance under these controls.
* **As coordinate symmetries.** Suppose the listed matrices are the entire supplied description, with each matrix individually identified. Every symmetry-respecting finite set of candidate devices, states or laboratories is fixed member by member. For a unitary $V$, the channel $\rho\mapsto V\rho V^\dagger$ belongs to some such finite set **if and only if** $V$ commutes with every $U\in\mathcal G_D$.

The physical constraints and the supplied data need not be the same list. In particular including $\rho$ among the data does not require every physical operation to conserve $\rho$.

## The space of settings

For $U$ in the group put $F_s(U)$ equal to the matrix obtained by replacing each eigenvalue $z$ with $\exp(\mathrm i s\arg z)$. The spectrum is finite, so every scalar function restricted to it is continuous. Even the choice at $-1$ causes no problem for a fixed $U$. Every matrix that commutes with $U$ commutes with $U^\dagger$ and with $F_s(U)$. The family is unitary, depends continuously on the setting $s$, and joins the identity to $U$. This construction needs no continuous choice of logarithm across different $U$.

Between settings $U,V$ use $U F_s(U^\dagger V)$. Every continuous real response attains all intermediate values. In particular the probability of $i$ in the first claim must equal $1/2$ somewhere. Positivity and normalization leave at most $1/2$ for any other outcome. There is no need for a sharp measurement or agreement across several inputs. More generally any continuous assignment to a countable set of points in a metric space is constant. Otherwise distance from one point would cover a nontrivial real interval.

These are facts about the collection of possibilities. There is no assertion that a system follows this curve, that any two nearby settings can be exchanged cheaply, or that one physically possessed device supplies all the others.

## Why a finite set cannot conceal a choice

Each member of $\mathcal G_D$ has an $n$-th root in the same group for every positive integer $n$, by taking $s=1/n$. For any group action on a finite invariant set, take $n$ to be the number of permutations of that set. The $n$-th power of any such permutation is the identity. This argument needs no continuity. Repeated or context-dependent names for identical objects can be discarded.

For example a finite set of maps on all input matrices must close under $f\mapsto \mathcal U\circ f\circ\mathcal U^{-1}$, where $\mathcal U(X)=UXU^\dagger$. Each $f$ must then satisfy $\mathcal U(f(X))=f(\mathcal U(X))$. Thus if the input is fixed, the output inherits all these symmetries. It need not equal the input. The converse holds for a single equivariant map by taking its singleton.

For a unitary channel this equation only immediately gives $UV=zVU$ for some scalar $z$. Indeed, two equal unitary channels have implementing matrices that differ by a scalar, since their relative unitary commutes with all matrix units. Determinants give $z^N=1$ in dimension $N>0$. Now take an $N$-th root of $U$ in the group and apply this same argument to the root. Passing back to $U$ kills the scalar exactly. This proves the criterion without any choice of phases for the menu.

The test establishes the existence of an invariant candidate. Whether a particular device is present remains a physical question. The identity always passes. If some data are specified only as an unordered collection there may be extra symmetries, and one must also check those.

## Lean evidence

* [Functional calculus](formal/ControlFunction.lean), [continuous settings](formal/ControlArc.lean), [roots](formal/ControlRoots.lean), [intermediate and countable values](formal/ControlRange.lean), [mixed-state measurement](formal/ControlRead.lean).
* [Finite actions](formal/ControlFinite.lean), [sets and maps](formal/ControlActions.lean), [global phases](formal/ControlChannel.lean), [unitary criterion](formal/ControlSelected.lean).
