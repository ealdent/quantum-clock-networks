# What if every label already has a name?

[Study 26](README.md) · [The two linear systems](LinearMove.md) · [A stationary device model](StationaryMeter.md)

Suppose the static data distinguish the basis labels and all conserved charges are diagonal in that basis. **A reversible candidate can take one label to a different label with certainty exactly when two tests pass.** The labels must have equal charges and be connected in the graph below. If they pass, the same data also allow every probability from zero to one.

Here a candidate is a unitary conserving every specified charge whose channel can appear in a finite list respecting all unitary symmetries of the data. A candidate may still be impossible to build with the interactions actually available. The question is how far static selection and conservation take us on their own.

## Build a graph before imposing conservation

Work in finite positive dimension. Let $D$ denote the specified matrices. Some are diagonal and together separate the labels. For each two distinct labels at least one of those diagonal matrices has different values there. No hypothesis is made about the remaining matrices. Draw an undirected edge between two labels whenever **any** supplied matrix has a nonzero entry between them, in either direction.

Inside each connected component group together the labels with identical values of all conserved charges. Call each resulting group a class. A path used to define the connected component can run through any values of the charges.

**The candidates are precisely the unitary matrices acting within the classes.** Indeed, commuting with the separating matrices forces a symmetry to be diagonal. Commuting with the rest forces its diagonal entries to be constant on each connected component. Every such diagonal matrix also commutes with the adjoints. Commuting with these symmetries in turn forbids entries between components. Charge conservation removes exactly the remaining entries between different charge values. The [linear criterion](LinearMove.md) completes the test.

* A transposition inside a class exchanges two specified labels while leaving all others alone.
* Varying the candidate continuously between the identity and the transposition gives every intermediate squared amplitude. This uses a parameter on a set of matrices. No rule relates it to a duration or says to visit those settings.
* A diagonal density $M=\operatorname{diag}(p)$ can change precisely when some class contains unequal populations. To require $M$ to stay fixed, include $p$ as one more charge.

The [three-level example](LinearMove.md#two-forbidden-couplings-can-specify-a-legal-move) illustrates why the order of the tests matters. $0$ and $1$ have the same energy. They are connected only via $2$, which has a different energy. Discarding $2$ before forming the graph would miss the permitted exchange. No visit to $2$ is required.

## How often can a second label differ?

Weight the starting label $j$ by $p_j$. Compare it with the outcome in the same basis for column $j$ of a candidate $U$. This is the statistic
$$
 d(U)=\sum_j p_j(1-|U_{jj}|^2).
$$
Let $m$ be the total population of classes containing at least two labels. The exact range is **$[0,m]$**, including both endpoints. No label in a singleton class can move. For the maximum, pick a permutation inside the classes moving the largest possible number of labels. If it fixes $i$ in a nonsingleton class, interchange its assignments for $i$ and a different member. Both labels now move and all others keep their assignments, contradicting maximality. Connectedness supplies all intermediate values. Requiring $UMU^\dagger=M$ gives the same result with the classes further divided by equal population.

For instance, give three labels weight $1/5$ each and one label weight $2/5$. Suppose the three form one class and the fourth is isolated. A three-cycle gives mismatch $3/5$ while leaving the entire density matrix fixed. A measurement of the system alone cannot distinguish the result from doing nothing. An independently retained label is extra information.

## No succession is required to see this statistic

For each candidate preserving $M$, specify a single joint state of two coexisting registers,
$$
 W_U=\sum_j p_j |j\rangle\langle j|\otimes |u_j\rangle\langle u_j|,\qquad
 u_j=\text{column }j\text{ of }U .
$$
This is a separable mixture written directly in terms of vectors. No operation needs to have run. Both marginal states equal $M$. The joint state commutes with every specified charge on the second register plus **any** diagonal charge on the first. It also commutes with $A\otimes B$ for independent unitary symmetries $A,B$ of the static data. Each column is supported inside one component, where such a symmetry acts by a single phase.

The probability of the pair $(j,i)$ is exactly $p_j |U_{ij}|^2$. Even the full conditional state on the second register given an occupied tag is the corresponding pure column. Thus every mismatch above has a stationary realization with the same marginals and the same label statistics. We have added a second register and specified its correlations. Fixing that joint state would supply information beyond the one-register input. The construction does not reproduce arbitrary interventions on the first register or an independently imposed causal structure.

The two statements differ. Static data restrict which matrices could act. A specified joint state can force its labels to differ. Neither supplies an event in which one becomes the other.

## Evidence

* [Symmetries](formal/BasisSymmetries.lean), [support](formal/BasisLinks.lean), [exchanges](formal/BasisExchange.lean), [continuity within the candidates](formal/LinearRange.lean), [all probabilities and changes of state](formal/BasisProbability.lean), [three levels](formal/BasisExample.lean).
* [Joint maximum](formal/BasisDerange.lean), [range](formal/BasisMismatch.lean), [fixed state](formal/BasisSame.lean), [joint density](formal/BasisTag.lean), [marginals and stationarity](formal/BasisMarginals.lean), [independent symmetries and combined existence](formal/BasisCoexist.lean).
* [Exact check](checks/basis_links.py) compares both linear systems to the graph for every graph and every charge partition on three labels. It also checks the three-cycle and a complex unitary on four labels.
