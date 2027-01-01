# Which schedules of many records work?

[Study 26](README.md) · [Two records](RecordOrder.md) · [A prescribed order](Patterns.md) · [Proof inventory](lean.tsv)

An observer can sometimes infer a unique sequence **among candidate devices with a specified access rule**. We can decide this for any finite number of settings and records, including joint effects that are invisible in each individual record. We can also determine the smallest number of positions any step must handle together.

The test starts from static matrices. The hypothesis it evaluates is a sequence. Its definition specifies where the setting information can go. A success says such a sequence is possible. It does not entail its occurrence.

## The table

At a finite set $J$ of positions let $x$ denote the whole assignment of settings, and $y$ the whole assignment of outcome labels. Every assignment of settings is included. A finite system has a matrix $K_x(y)$ for each case. Assume
$$
 \sum_y K_x(y)^\dagger K_x(y)=I,\qquad
 [K_x(y),H_i]=0
$$
for the specified Hermitian charges $H_i$. The charges can fail to commute with each other. The model resolves one branch matrix per complete record. Multiple Kraus labels can be kept as part of the record. Losing access to them changes the question.

For $A\subseteq J$, sum the effects of all records agreeing on $A$.
$$
 E_A(x,z)=\sum_{y:\ y|_A=z} K_x(y)^\dagger K_x(y).
$$
Call $A$ **autonomous** if this depends only on $x|_A$. It is a property of the whole group. For instance, a setting at C may choose whether the two fair bits at A and B agree or disagree. Reading either one alone gives no hint. Their joint distribution depends on C.

The [reference test](RecordOrder.md#what-can-be-tested-from-inside) can compare any two proposed effects at a cut. If the matrices are already known, the test is just equality of finite sums. Testing every input is a stronger demand than fitting data at one particular system density.

## The exact criterion

Propose an increasing chain of groups from the empty set to all positions. Each step grants access to the settings at the newly included positions. The interaction may depend on the settings available so far and the previous record. It must be unitary on the system and a fresh neutral ready pointer and respect every specified charge. It preserves earlier labels. There is no requirement that different steps use a common unitary, or even the same controlled operation at two different settings.

**The sequence reproduces every branch matrix on every input if and only if every group along the chain is autonomous.**

1. **Necessity.** At the end the matrices are $K_x(y)$. Summing the squared amplitudes over each refinement recovers the previous effect, by completeness. Working back from the end therefore recovers exactly $E_A$ at every cut. Working from the beginning, the cumulative branch at that cut used only available settings. Thus all the tests must pass.
2. **Sufficiency.** At intermediate cuts choose $M_A=\sqrt{E_A}$, with identity at the start and the original $K_x(y)$, including their phases, at the end. For each previous record, the sum of the next effects equals $M_A^\dagger M_A$. The [conserving extension](formal/OrderFactor.lean) gives a full unitary coupling the system to a ready pointer whose branches multiply $M_A$ to the required next matrices. The construction uses the same interaction for every completion of the visible settings. It works when $M_A$ is singular. Inconsistent record refinements are assigned zero amplitude.

The formal statement permits a pointer indexed by full records at each step. Unexposed entries are filled with fixed defaults. This deliberately leaves ample memory. The width below counts positions that arrive together and says nothing about the minimum memory dimension. If settings never vary, all the cut equalities hold and every proposed order passes.

## Which steps have to occur together in the proposed explanation?

Write $\mathcal F$ for the autonomous groups. The empty and full sets belong to $\mathcal F$. Also
$$
 A,B\in\mathcal F\quad\Longrightarrow\quad A\cap B\in\mathcal F .
$$
Indeed the overlap is obtained by further marginalization from either group. For two settings agreeing on the overlap, one can form a setting agreeing with the first on $A$ and the second on $B$. Thus the two overlap distributions agree. This uses a full product of available settings. Unions need not work, as in the fair-bit example.

Suppose each step can receive at most $m$ new positions. The following test is necessary and sufficient.
$$
 \text{For every nonempty }A\in\mathcal F,\quad
 \text{some }B\in\mathcal F\text{ satisfies }B\subsetneq A,\quad |A\setminus B|\le m.
$$
The least such $m$ is the minimum width. With nonempty $J$ it equals
$$
 \max_{\varnothing\ne A\in\mathcal F}\,
 \min_{B\in\mathcal F,\ B\subsetneq A}|A\setminus B|.
$$

**A procedure without backtracking.** Start at $J$ and remove any nonempty group of at most $m$ positions leaving an autonomous set. Repeat until stuck. Every choice gives the same terminal set. It is empty exactly when a schedule exists. Reverse the removals to get a working schedule. For $m=1$ each move tests whether one possible last position can be removed.

To see why, let $T$ be an autonomous set with no permitted removal. If $T\subseteq A$ and a step goes from $A$ to $B$, then $T\cap B$ is autonomous and omits at most $m$ elements of $T$. Therefore $T\subseteq B$. Every such $T$ survives every search that starts at the full set. Two terminal results must contain each other. This proves necessity even for groups never visited by a particular search. Existence of a terminal result follows by finite descent.

## Scope and checks

This is a fixed schedule test. It does not classify mixtures of orders, adaptive choices of which party comes next, or arbitrary quantum input ports. For broader models see [Abbott et al. on multipartite causal correlations](https://arxiv.org/abs/1608.01528v2), [Gogioso and Pinzani on conditional probability constraints](https://arxiv.org/abs/2303.09017v2) and [Chiribella et al. on the realization of quantum networks](https://arxiv.org/pdf/0904.4483v2#page=7).

* [Coarsening](formal/ScheduleSum.lean), [cuts](formal/SchedulePlan.lean), [refinement](formal/ScheduleStep.lean), [allowed circuits](formal/ScheduleRun.lean), [necessity](formal/ScheduleNeed.lean), [intermediate roots](formal/ScheduleRoot.lean) and [exact test](formal/ScheduleExact.lean).
* [Settings and records](formal/ScheduleMask.lean), [intersection](formal/ScheduleClosure.lean), [chains](formal/ScheduleChain.lean), [descending search](formal/ScheduleRoute.lean), [terminal sets](formal/ScheduleCore.lean), [width](formal/ScheduleWidth.lean), [greedy choice](formal/ScheduleDecision.lean) and [application to circuits](formal/ScheduleAccess.lean).
* [Independent reconstruction](checks/record_schedule.py) uses singular value decompositions to build all compatible circuits for 18 complex matrix tables through four records.
