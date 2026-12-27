# A unique order with an unchanged system

[Study 26](README.md) · [What counts as an order](Schedules.md) · [Two records](RecordOrder.md)

**Pick a nonempty finite order in advance. There is a strictly positive table of binary settings and records for which that is the only possible one-at-a-time order. The tested quantum system remains in its original state on every branch.** One static distribution of coexisting registers gives the same record statistics. Even knowing that the admissible order is unique would leave open whether those interactions took place.

The comparison is deliberately specific. The sequential hypothesis may use only settings available so far. The static alternative is a joint state with correlations between settings and records. It does not provide a mechanism for intervening on a setting while imposing the access restrictions of that hypothesis.

## What patterns are possible?

Let $J$ be a finite set of positions. A group is **autonomous** when its joint record distribution depends only on the settings in that group. Equivalently, settings outside the group can be varied without changing its marginal. In the quantum version take equality of marginal effects on every input. The [schedule theorem](Schedules.md#the-exact-criterion) tests this at every initial segment of a proposed order.

The possible families of autonomous groups are **exactly** the families $\mathcal F$ containing the empty and full sets and closed under intersections. This remains true under all of the following restrictions at once.

* Every setting and record is a single bit. Every combination has positive weight.
* The settings are independent fair bits. The records considered alone are also independent fair bits.
* The joint distribution can be as close as desired to independent uniform noise, even in relative error at every entry.
* The system and the entire setting-record pair are in a product state. The system can have any given stationary density.

Necessity is the [intersection argument](Schedules.md#which-steps-have-to-occur-together-in-the-proposed-explanation). The rest is a construction.

## From a family to a probability law

Write $T\Rightarrow j$ if every member of $\mathcal F$ containing $T$ contains $j$, and omit trivial implications with $j\in T$. No rule has an empty premise. These rules characterize $\mathcal F$. If $A$ is missing, the intersection of its allowed supersets is an allowed strict superset. An extra element gives a rule violated by $A$.

Let $\mathcal R$ be the rules, let $x$ be the setting bits, let $y$ be the records and write $N=2^{|J|}$. Put $\chi_T(y)=\prod_{i\in T}(-1)^{y_i}$. Choose $\lambda>0$ so that $\lambda|\mathcal R|<1$. The conditional law is
$$
 p_x(y)=\frac{1+\lambda\sum_{(T,j)\in\mathcal R}(-1)^{x_j}\chi_T(y)}{N}.
$$
Every entry is positive and $|N p_x(y)-1|\le \lambda|\mathcal R|$. Summing over $y$ cancels every nonconstant term by flipping one bit in $T$. Summing over $x$ cancels it by flipping $j$. Rows and columns both sum to one.

In the marginal on $A$, any term with $T$ extending outside $A$ vanishes by the same cancellation. If $A$ obeys every rule, every surviving setting belongs to $A$. Conversely, suppose $T\subseteq A$ and $j\notin A$ for one rule. Set all inputs to zero and change only $x_j$. On the event that all visible records are zero, that rule makes a strict decrease and all other surviving changes have the same sign. Thus precisely the required groups pass. This argument works for any list of nonempty premises, irrespective of how it was obtained.

## A stationary realization

Use the branch matrices $K_x(y)=\sqrt{p_x(y)}\,I$ on any nonempty finite system. They commute with every specified charge and satisfy
$$
 K_x(y)\rho K_x(y)^\dagger=p_x(y)\rho.
$$
Even after conditioning on a particular pair of setting and record, the normalized data state is exactly $\rho$. A stationary explanation uses the single density
$$
 \rho\otimes \sum_{x,y}\frac{p_x(y)}{N}|x,y\rangle\langle x,y|.
$$
This commutes with the system charge plus **any diagonal energy** on the pair of registers. Reading both labels and any question on the data gives the same probabilities as the scalar branches with uniform settings. The full joint density here is diagonal in the labels. This comparison preserves classical records and the data, without presupposing that coherence between different labels can be observed. See [the coherent construction](RecordOrder.md#what-can-be-tested-from-inside) for what can be kept in a different stationary realization.

**Unique sequence.** Choose $\mathcal F$ to consist of all initial segments of an arbitrary ordering. A permutation passes precisely when all of its own initial segments belong to this family. The unique compatible permutation is therefore the specified one. The argument works at arbitrarily small nonzero $\lambda$. At $\lambda=0$ every order passes. Exact identifiability need not give useful finite-sample confidence.

**An invisible last position.** For $n\ge 2$, choose $i$ and use only the rules
$$
 J\setminus\{j\}\Rightarrow j \qquad(j\ne i).
$$
Every collection of at most $n-2$ records is exactly uniform at every setting. Of the groups of $n-1$ records only $J\setminus\{i\}$ is autonomous. Every permutation ending in $i$ works and every other permutation fails. When $n$ is seven, even complete five-record data at every setting say nothing about which position must be last.

## Why this matters for the clock question

Two properties often treated as evidence for passage can be separated. Independent changes of settings can eliminate all but one proposed order. The actual joint law can at the same time have an entirely stationary representation with no change of the tested system. An inference to occurrence requires a physical reason to impose the sequential access rule on every explanation. A successful fit does not supply that reason.

The role of joint marginal dependence is related to work on signalling to groups and on causal constraints. See [Vilasini and Colbeck](https://arxiv.org/abs/2109.12128), [Gogioso and Pinzani](https://arxiv.org/abs/2303.09017) and [Abbott et al.](https://arxiv.org/abs/1608.01528). The proof here is for the stated finite table model. No claim of priority is made.

## Evidence

* [Implications](formal/PatternRule.lean), [binary products](formal/PatternPhase.lean), [table](formal/PatternTable.lean), [marginals](formal/PatternMarginal.lean), [detecting violations](formal/PatternReveal.lean) and [classification](formal/PatternExistence.lean).
* [Scalar branches](formal/PatternScalar.lean), [lifting to quantum data](formal/PatternLift.lean), [stationary distribution](formal/PatternStationary.lean) and [combined theorem](formal/PatternWorld.lean).
* [Permutations](formal/PatternOrder.lean), [unique order](formal/PatternOnly.lean), [hidden dependencies](formal/PatternHide.lean) and [prescribed last position](formal/PatternLast.lean).
* [Exact enumeration](checks/closures.py) checks 2,321 families on one through four positions. Of the 2,271 families on four positions, minimum widths one through four occur 1,603, 644, 23 and 1 times respectively. [The last-position check](checks/last_slot.py) tries every permutation through seven positions with strictly positive integer weights within six parts per billion of uniform.
