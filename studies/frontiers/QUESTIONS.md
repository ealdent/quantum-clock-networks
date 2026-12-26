# Can independent observers rule out every stationary explanation?

**Sometimes. We can decide exactly what the answer depends on for fixed finite hardware.** There is a finite list of local questions. If one allowed stationary state matches all the agreement rates on that list, no longer conversation using the same local energy restrictions can separate the two inputs. If there is no such state, the list itself exposes the discrepancy.

This statement compares **predicted probability laws**. Knowing a list of measurement settings does not mean a finite number of trials determines those probabilities exactly. And the decision about whether a preparation rule admits a state can itself be hard.

## Start with two clocks and two meters

Lina has a two-level clock and a two-level meter. Max has one of each too. Each clock or meter has energies 0 and 1. For either person, the four possible energy labels are low-low, low-high, high-low and high-high. The middle two each have total energy 1. A conserving measurement can compare those two possibilities.

Give each person six buttons. Four ask about the four individual possibilities. The other two compare the middle alternatives at two different phases. Each person makes one private choice and reports one bit. Now count the fraction of matching bits for each of the 36 pairs of buttons.

* **Proposed source.** The two clocks share a Bell state, a coherent superposition of both low and both high. The meters share a second, independent Bell state.
* **Separate stationary preparations.** Remove the phase of each pair independently. Two of the 36 agreement rates drop from 75% to 50%. The other 34 stay the same. [Every independent stationary input](NEAREST.md) predicts an average of 50% in those two cells. Those two rates alone are enough.
* **One prearranged source.** Remove only phases between different total energies of all four devices together. All 36 rates stay the same. Every allowed follow-up comparison does too.

This is a [reproducible calculation](../../explainer/index.html#check/time/check_clock_questions). The [general proof](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.internal_test) rules out *every* independent stationary product when the clocks and meters have an energy transition that can be compared locally. It includes unequal and degenerate energy levels, mixed states and initially untrusted question registers.

## What counts as the same restrictions?

Specify the registers, the Hamiltonian of each site, the allowed input states and the controls. A stationary input is unchanged by free evolution under the sum of the site energies. Require the same preparation to account for every question. Prior entanglement and quantum memories are allowed if included in those registers and permitted by the input rules.

For the local theorem we assume access to any binary comparison within a fixed local energy. The [programmed detectors](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.local_only) factor into two local measurements. A [trusted intervention on each neutral switch](RENEW.md) supplies independent questions. Each one can select only its own comparison. The input cannot be replaced after the choices. No third system supplies a reference that evades the energy law.

For more complicated experiments, each branch must commute with deleting coherences between distinct energies **at each site**. This includes [operations with a specified energy change per Kraus term](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.shifted), in particular conserving unitaries and projectors. Follow-up choices can use the full earlier transcript. The final event must preserve both local energies. These are restrictions on the operations, not a requirement that the intermediate states be stationary.

A device that exchanges energy between the two sites can require the joint version below. An alternative that changes the available hardware needs its own argument. The [controlled-link experiment](VISIBILITY.md) allows arbitrary memory dimensions and a different meter delivery subject to specified wiring. Its phase switches control the input before delivery. Here we hold the input registers and question operators fixed.

## A finite criterion for every adaptive record

Write $R$ for the proposed state. In the density matrix, keep an entry between two alternatives exactly when Lina's energy is the same in both and Max's energy is also the same in both. Call the result $V(R)$. It can retain complex off-diagonal entries within degenerate energy spaces.

For any preparation rule $C$ on the input registers, a stationary explanation exists **if and only if** there is a density matrix $S$ satisfying all three requirements

$$
 S\in C,\qquad [S,H_A+H_B]=0,\qquad V(S)=V(R).
$$

Here and below the two local Hamiltonians act on their respective factors. [Lean proves this equivalence](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.criterion) and [its realization with internal choices](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.complete). For linear constraints on $S$ this is a finite positive-matrix feasibility problem. Product independence is a nonlinear constraint.

**Why a longer conversation cannot help.** Deleting the unobservable entries commutes past each operation on every branch of the history. It makes no difference to the final effect. Thus equality of the two visible matrices gives [equality for every finite transcript](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.full_path), including unnormalized probabilities. The proof works branch by branch, without assuming that later questions ignore earlier answers.

**Why the list is sufficient.** For each local energy with $d_e$ basis vectors use one button per ordered pair within that space, or $\sum_e d_e^2$ buttons. A diagonal button uses $M=|i\rangle\langle i|$. For $i\ne j$ use

$$
 M_{ij}=z|i\rangle\langle j|+\bar z |j\rangle\langle i|,\qquad z=(1+i)/\sqrt2 .
$$

The two effects are $(I\pm M)/2$. An agreement probability for buttons $M,N$ is $(1+\operatorname{tr}R(M\otimes N))/2$. Reversing the ordered pair gives the other phase needed to recover a complex entry. [The inverse formula](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.recover) works on an arbitrary complex matrix. Applying it at both sites recovers every entry of $V(R)$. The count is sufficient. We do not assert a minimum number of settings.

If two probability tables differ by at most $\epsilon$ per rate, [every retained matrix entry differs by at most $2\epsilon$](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.entries). In particular a matched clock and meter coherence with product of magnitudes $w$ forces [a discrepancy of at least $w/2$](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.tolerance) against any preparation with that clock coherence absent. This is a bound on the true probabilities. It does not include the sampling error of estimating all the rates.

## What if the rates nearly agree?

Suppose the two predictions differ a little in several cells. Can the observers make that difference arbitrarily large just by talking longer and reusing the same systems? **No.** There is one error bound for a conversation of any finite length. It covers an event like “the last three answers agree” just as well as a single complete transcript.

Let $d$ be the joint dimension of the two labs, excluding the switches. Assign weight $c_p=1$ to a button that checks a single possibility and $c_p=1/2$ to a phase comparison. Write $a_{pq}(R)$ for the predicted agreement rate at buttons $p,q$. Compute

$$
 D^2(R,S)=\sum_{p,q} c_p c_q \left(a_{pq}(R)-a_{pq}(S)\right)^2.
$$

For every allowed follow-up event $F$ on the same input,

$$
 \left|\Pr_R(F)-\Pr_S(F)\right|\leq \sqrt{d}\,D(R,S).
$$

The formula starts from [the recorded joint law](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.from_records). It bounds the *unconditional* probability of the event. Conditioning on a rare success can magnify small errors. Drawing new copies changes the input and its dimension.

**Proof.** The buttons are orthogonal in the matrix inner product. Their squared lengths are 1 or 2, which explains the weights. [Summing the squares](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.euclidean) gives $4D^2=\sum_{ij}|V(R)_{ij}-V(S)_{ij}|^2$. The whole experiment reduces to [one binary effect](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.reduce) on the visible input. At each round we pull each possible final decision back through its branch and sum over the outcomes. The resulting effect $E$ has $0\le E\le I$. Subtracting the identity from $2E$ costs nothing in a difference of normalized probabilities. Its [squared matrix norm is at most $d$](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.budget) because $\operatorname{tr}(E(I-E))\ge0$. Cauchy–Schwarz now gives the bound.

[Lean checks the physical version](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.physical_bound) for complete quantum instruments whose terms each have fixed energy changes at both sites. These operations can depend on the entire transcript. The [general statement](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.adaptive) needs the two deletion rules and the ability to pull all conditional binary tests back to binary effects. Arbitrary rescalings of probabilities are excluded.

## What if the observers can test the whole system?

A joint detector need only preserve the **total** energy. Write $\Delta(R)$ for the matrix retaining all entries with equal total energies. Now the [only stationary state](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.unique) that could match every allowed joint experiment on those registers is $\Delta(R)$ itself. Thus a stationary explanation exists [exactly when the rules permit that matrix](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.membership). This uniqueness requires access to all the relevant tests. It need not hold for one chosen readout.

## A general obstacle to proving passage

Suppose the proposed input is allowed and two things are true.

1. If the suppliers can prepare a state, they can also prepare its common time translation. No starting time is privileged.
2. If two states are allowed, their equal mixture with no accessible record of the coin toss is also allowed.

Then [a stationary explanation always exists](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.survives), even for all the joint tests. For a nonzero energy difference $g$, mix the current state with its translate by half a period $\pi/g$ in units with $\hbar=1$. That cancels the entries at this difference. Previously canceled entries remain zero. After finitely many such choices only equal-total-energy entries remain. Nothing depends on a limit, regular spacing or a genericity assumption.

The [converse obstruction](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.forbidden) is useful. If a common time origin is free but the stationary replacement is forbidden, there are two individually allowed preparations, indistinguishable from the proposed input by all those experiments, whose **fair mixture is forbidden**. Separate suppliers can be required to prepare independent states. A shared random choice between two product preparations can introduce a correlation, violating this requirement.

Keeping the coin inside can change the answer. If its value is recorded in orthogonal energy eigenstates and the **whole** state must be stationary, [each positive-weight branch must be stationary](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.sectors). For a product on each branch, [each factor must be stationary too](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.exposed). This defeats the [shared-phase explanation](SHARED.md). More generally, [conditioning on an energy-invariant record](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.branches) after any of the stated total-energy covariant branches preserves stationarity. A measurement sensitive to phase between different energies requires separate analysis.

## What the result establishes

The stronger stationary claim fails when independent sources carry a measurable phase that stationarity would exclude. The phase is already present in the proposed input. The same comparison can be made in a single readout. Neither the evidence nor the theorem explains why the experiment has a first operation followed by a second.

Information loss under symmetry restrictions and reconstruction from a spanning set of measurements are established ideas. See [Bartlett, Rudolph and Spekkens](https://arxiv.org/abs/quant-ph/0610030), [Marvian and Spekkens on modes](https://arxiv.org/abs/1312.0680) and [Centeno and colleagues on the limitations of local tomography](https://arxiv.org/abs/2407.21688). The specific contribution here is the checked connection among finite internal controls, a uniform entrywise error guarantee, the stationary feasibility test and the failure of closure under a forgotten choice. This is an application and synthesis. Its independent novelty has not been established.

[Which transitions work?](VISIBILITY.md) · [When memories can mislead](MEMORIES.md) · [What finite evidence can show](EVIDENCE.md) · [Return to time](REVIEW.md)

## Lean proofs
* [Recover a complex entry](../../explainer/index.html#source/studies/formal/ClockInterveneMenuLocal.lean)
* [Bound the reconstruction error](../../explainer/index.html#source/studies/formal/ClockInterveneMenuTwo.lean)
* [Preserve all histories](../../explainer/index.html#source/studies/formal/ClockInterveneMenuPaths.lean)
* [Decide whether a stationary alternative exists](../../explainer/index.html#source/studies/formal/ClockInterveneMenuRecord.lean)
* [Choose a local probe internally](../../explainer/index.html#source/studies/formal/ClockInterveneMenuProgram.lean)
* [Check locality of the detectors](../../explainer/index.html#source/studies/formal/ClockInterveneMenuHardware.lean)
* [Compare the entire experiment](../../explainer/index.html#source/studies/formal/ClockInterveneMenuResolve.lean)
* [Identify the unique joint candidate](../../explainer/index.html#source/studies/formal/ClockInterveneMenuJoint.lean)
* [Locate the forbidden mixture](../../explainer/index.html#source/studies/formal/ClockInterveneMenuOrigin.lean)
* [Include records in the energy law](../../explainer/index.html#source/studies/formal/ClockInterveneMenuFlag.lean)
* [Check the criterion for independent supply](../../explainer/index.html#source/studies/formal/ClockInterveneMenuSeparated.lean)
* [Weigh the two types of button](../../explainer/index.html#source/studies/formal/ClockInterveneMenuMetric.lean)
* [Measure the whole visible difference](../../explainer/index.html#source/studies/formal/ClockInterveneMenuDistance.lean)
* [Bound the effect of a binary readout](../../explainer/index.html#source/studies/formal/ClockInterveneMenuCentered.lean)
* [Allow adaptive choices and arbitrary events](../../explainer/index.html#source/studies/formal/ClockInterveneMenuAdaptive.lean)
* [Include quantum instruments](../../explainer/index.html#source/studies/formal/ClockInterveneMenuKraus.lean)
* [Start from the recorded joint law](../../explainer/index.html#source/studies/formal/ClockInterveneMenuCalibration.lean)
