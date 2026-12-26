# Which part of a quantum clock fixes the history?

Research notes for the quantum clock networks project · 26 December 2026 · AI-assisted mathematics and verification · Unreviewed

**Whether time emerges from a quantum clock depends on what is counted as given, and the dependence can be stated exactly.** A stationary state, its constraint and the dial on which the clock is read are each compatible with a system that changes and with one that never does. Two additions change that. A finite clock whose energy operator connects the readings and does not interact with the system fixes the system's law of change up to a change of basis and an added constant. The ideal continuous clock is on the other side of that line. A division of the rest of the universe into parts fixes how the entanglement between the parts changes from reading to reading, for any clock, ideal or not. The order of the readings themselves comes out of the solutions when the parts interact, and by no rule when they do not or when there are no parts. For several commuting constraints the readings are in a line exactly when there is one independent interaction among them, and a line with equal halves obeys Schrödinger's equation.

These are proposed results for review, without a claim of priority. A [check of the literature](prior/README.md) found no paper that states the three main theorems, and found each of them a short step from results in print. The frame that freezes an ideal clock is the trivialization map of Höhn and coauthors. The quantity that orders the readings is Zanardi's operator entanglement. The nearest paper, a 2026 preprint by Stoica, has the negative result for ideal clocks and argues that a finite clock is as ambiguous when only its ticks and its solutions are given. The check was a search, so it can show overlap and cannot show that anything is new. See [Prior work](#prior-work).

## The line of attack

The five earlier studies in this folder ask whether some body of data contains a history: undated snapshots, records, correlations, a geometric clock. Each finds a static alternative with the same data. All of them hold one thing fixed, the rule that says which system observable at one clock reading is the same observable at another. This study varies that rule and asks what survives.

A **dial** is a measurement of the clock, projections $Q_k$ that sum to one. A **frame** is a change of description that keeps every reading and redescribes the system separately at each one,

$$W=\bigoplus_k g_k .$$

The Schrödinger and Heisenberg pictures differ by a frame. A statement about change between readings has content only if no permitted frame alters it. The method is to list what is given, find the frames that keep it, and find what those frames cannot change.

| What is given | Frames that keep it | What no such frame can change | Checked in Lean |
|---|---|---|---|
| A constraint and one stationary vector, no dial | Every unitary that commutes with the constraint | Nothing about change. A vector in which the system oscillates is carried to a product vector. | [Commutant](spectrum/Commutant.lean) `freezes`, `not_local` |
| One stationary vector and a dial | All frames | The weight of each reading | [Freedom](gauge/Freedom.lean) `histories`, `weights` |
| A space of physical vectors and a dial whose readings carry no information | All frames | The dimension and the reading weights | Parts: [Average](code/Average.lean) `frozen`, [Neutral](code/Neutral.lean) |
| A law for each tick of a closed dial | All frames | The loop product up to conjugation | [Monodromy](gauge/Monodromy.lean) `classification` |
| The same, with a pointer basis kept at every reading | Changes of pointer phase | Every transition probability between pointer values, and the interference relation among four amplitudes | [Pointer](gauge/Pointer.lean) `transition`, `interference` |
| **A constraint without interaction on a finite dial whose readings the clock energy connects** | **Only frames that are the same at every reading, up to a number** | **The system's energy operator up to a change of basis and an added constant** | [Rigid](rigidity/Rigid.lean) `rigid`, `law`, `not_frozen` |
| A constraint without interaction, ideal continuous clock | Frames that vary with the reading | Nothing about the law (Stoica) | [Rigid](rigidity/Rigid.lean) `derivative` gives the algebraic step |
| **One stationary vector, a dial of any kind and a division of the rest into two parts** | **Frames that act on each part separately** | **The entanglement spectrum between the parts at every reading** | [Entangle](parts/Entangle.lean) `spectrum_local`, `changes` |
| A law for each tick and the same division | The same | Whether each tick acts on the parts separately. A law can be stopped only then. | [Restricted](parts/Restricted.lean) `freezable_iff`, `cnot_clock` |
| **All solutions, a dial whose readings are not numbered, and the same division** | **The same, and any renaming of the readings** | **For a law $e^{-itX}$ over a short range: the order of the readings up to reversal if the parts interact, and no order at all if they do not** | [Emerge](order/Emerge.lean) `order_iff_interaction`, `no_interaction_no_order` |
| **Several commuting constraints, all solutions, and the same division** | **The same** | **Whether the readings are in a line. They are, near every reading, exactly when the constraints contain one independent interaction. With two or more no steady rule orders them** | [Count](line/Count.lean) `line_iff`, `two` |

Rows two to four say that the physical vectors and the dial hold no dynamics at all. Row six says where the dynamics is held. Row eight and the last two rows are the positive statements that use the physical vectors alone.

## The uniqueness theorem

Take a clock with $N$ readings and a system space $\mathcal H_S$. Write the dial as $Q_k=|k\rangle\langle k|\otimes 1$ and a constraint without interaction as $H=h\otimes 1+1\otimes s$, with $h$ the clock's energy matrix on the dial basis. Let $W=\sum_k |k\rangle\langle k|\otimes g_k$ with no $g_k$ equal to zero, and suppose $W$ carries $H$ to another constraint without interaction,

$$WH=H'W,\qquad H'=h'\otimes 1+1\otimes s' .$$

Between two different readings this equation reads $h_{lk}\,g_l=h'_{lk}\,g_k$. So wherever the clock energy has a matrix element between two readings, the two system frames are proportional. If those matrix elements connect all the readings,

$$g_k=c_k\,g\quad\text{for one } g \text{ and numbers } c_k\neq 0,\qquad s'=g\,s\,g^{-1}+\text{constant} .$$

The frame is a relabelling of the clock and one fixed change of basis of the system. It cannot turn a changing system into a still one: if $s'$ is a number, $s$ was a number already. The proof is four lines of block algebra and holds over any field. See [rigidity](rigidity/README.md).

The hypothesis is met by the standard finite clock. For $N$ equally spaced levels and the dial of phase states, every matrix element of the clock energy between different readings is nonzero. The [check](rigidity/check.py) confirms this exactly for $N=2,3,5,7,11$. If the clock energy is diagonal on the dial, nothing is fixed (`loose`).

## Why the ideal clock is different

For a derivative $d=-i\,\partial_\tau$ and the frame $g(\tau)=e^{i\tau s}$ one has $dg-gd=gs$, and then $g\,(d+s)=d\,g$. The frame removes the system's energy operator entirely. This is the trivialization map of Höhn and Vanrietvelde and of Höhn, Smith and Lock, and Rijavec's change to the Heisenberg picture. Stoica uses it to show that an ideal clock fixes nothing about the law. A derivative has no matrix elements between different readings in the sense the theorem needs, so the frame may vary from one reading to the next.

The finite version can be computed exactly. Give the clock levels $0,\dots,N-1$ and let the system's levels $n$ lie among the same numbers. The frame that raises the clock level by the system level, around the circle of $N$ levels, keeps the dial of phase states. It carries the constraint in which nothing happens to

$$H_c\otimes 1-1\otimes H_S+N\,\Pi ,$$

where $\Pi$ projects on the pairs whose clock level is below the system level ([Wrap](rigidity/Wrap.lean) `raised`). The first two terms are a clock and a moving system without interaction. The two constraints have the same physical vectors (`same_physical`) and differ only by the last term. In absolute units its size is $2\pi$ divided by the spacing of the dial, and it sits where the clock's energy is within the system's energy range of the edge of the clock's band. A clock with levels unbounded in both directions has no edge and no such term.

So the entire difference between a universe that evolves and one that does not, when both are read on the same finite dial, is a term in the constraint that vanishes on every physical vector.

## A division into parts

The frame that freezes an ideal clock is $g(\tau)=e^{i\tau s}$. If the rest of the universe is a pair and only frames that act on each part separately are permitted, this frame is permitted exactly when the two parts do not interact. So the ideal clock's ambiguity is confined to what each part does by itself.

The statement on the solutions is simpler and needs no energy operator. Write the conditional vector at a reading as a matrix $X$ with rows for the first part and columns for the second. A frame on the parts sends $X$ to $aXb$, the state of the first part $XX^\dagger$ changes by a change of basis, and its spectrum does not change ([Entangle](parts/Entangle.lean) `spectrum_local`). By the Schmidt decomposition nothing else survives. A history that passes from $|00\rangle$ to $\tfrac35|00\rangle+\tfrac45|11\rangle$ is made constant by a frame that mixes the parts and by no frame that respects them (`mix_stops`, `changes`).

The general form: if the permitted frames form a group $H$, a law can be stopped exactly when every tick lies in $H$, and a history can be made constant exactly when its values lie in one orbit of $H$ ([Restricted](parts/Restricted.lean)). See [parts](parts/README.md).

## Three tests

**Can this dial have a free clock at all?** If some frame removes all interaction from a constraint, the block of the constraint between readings $l$ and $k$ is $h_{lk}\,g_l^{-1}g_k$. Multiplied around any closed walk these give a number. One closed walk whose product is not a number rules out every frame ([Loop](rigidity/Loop.lean) `obstruction`). The example has blocks $1$, $X$, $Z$ around three readings. The test is necessary and not sufficient: `freed_iff` in [Rigid](rigidity/Rigid.lean) gives the complete condition, which adds a requirement on each single reading.

**Do the readings relate by unitary maps?** On a complete dial, the conditional vectors of every physical vector have equal length at all readings exactly when $PQ_kP=P/N$ for every reading ([Neutral](code/Neutral.lean) `equal_length_iff`). This is the condition that a reading reveals nothing about which physical vector is present. A two-level clock read in its energy basis fails it.

**Does the spectrum allow a split?** Energies labelled by pairs are sums of a clock part and a system part exactly when opposite corners of every rectangle of labels have equal sums ([Sumset](spectrum/Sumset.lean)). A known finite clock spectrum and the total spectrum determine the system spectrum ([Cancellation](spectrum/Cancellation.lean) `law`). The total spectrum alone does not: six equally spaced levels are a two-level clock with a three-level system in two ways, with system gaps 2 and 1.

## What this says about emergence

It does not confirm or refute that physical time comes from clocks. It replaces the question with one that has a definite mathematical answer for each choice of what is physical.

1. If only the solutions of the constraint are physical and the rest of the universe is one undivided system, a universe that evolves relative to a given dial and one that is frozen relative to it are the same object in two frames. This holds at every finite size and needs no limit.
2. If the constraint is physical away from its solutions, has a finite clock and has no interaction in some frame, the evolution is forced and is unique in the sense above.
3. In the ideal limit the second statement fails. The limit removes exactly the term that made it true.
4. If the rest of the universe is divided into parts, the first statement fails on the solutions alone. A change in the entanglement between the parts is the same in every description that respects the division, for finite and ideal clocks alike. What each part does by itself remains a matter of description.
5. The order of the readings need not be supplied. If the solutions follow a law $e^{-itX}$ and nothing says which reading is next to which, the readings have an order over a short range exactly when $X$ makes the parts interact ([order](order/README.md)). One solution is enough to show it. For two two-level parts with coupling $a\,XX+b\,YY+c\,ZZ$ and evenly spaced readings, a rule can also tell the two directions apart exactly when $a$, $b$ and $c$ are all nonzero.

6. Which constraints do this is now known for commuting constraints on two parts of finite size ([line](line/README.md)). What matters is the number of independent interactions among them. With none, all readings are one place. With one, the readings are in a line. With two or more, every rule that finds a middle one of three readings changes its answer under arbitrarily small changes, so there is no single time to find.
7. The law need not be supplied either. If the readings are in a line and a halfway reading divides a change into two equal changes, there is one energy operator and one number for each reading, unique up to zero, unit and direction, and the solutions obey Schrödinger's equation in that number.

What emerges with a clock is therefore one of three things. The first is a rule of persistence: which system observable at one reading is the same observable at the next. The stationary vector does not contain it. The dial does not contain it. A finite clock energy that connects the readings supplies one, and only one. The second needs no such rule. It is the change of a quantity that can be compared across readings without identifying observables, and the entanglement spectrum between two parts is the complete list of such quantities for a pair. The third is the order of the readings, which needs neither a numbering of the dial nor a clock energy. It needs parts that interact.

In short: a clock and one system cannot tell time by the solutions alone, and a clock and two systems that interact can. That now covers the order of the readings as well as change between them. It covers durations and the law as well, when the constraints contain one independent interaction and halves are equal. It is an order among readings that are all present in the constraint together. Nothing in it moves from one to the next.

Two interpretive steps are not settled here and may not be mathematical questions: whether the constraint off its solutions is physical, and where a division into parts comes from.

## Relation to the earlier studies

Each earlier negative result has the form: data of some kind are reproduced by a static alternative. The table above gives one exact version of that pattern for data read on a dial. Records in a fixed pointer basis are the first kind of data that pin anything, which matches the role of conserved pointers in [clock-emergence](../clock-emergence/README.md). The results there and in the black hole and JT studies are not rederived here.

The loop test has been applied to the [JT clock](jt/README.md). It passes, and could not have failed, because the reading runs along one open line. The constraint there cannot choose among three rules for what stays the same, each with its own clock energy built from the dilaton: the gain, the slope at the corner, and a third that involves the flow selected by the vacuum on a fixed interval. A division of the matter into parts does not choose either, unless the frames between the rules fail to respect it. The theory supplies divisions of both kinds ([cuts](cut/README.md)). The source paper labels cuts of a ray by proper distance, and on solutions with a sharp gain such a cut moves through matter that is still, by an amount set by the width of the diamond over the curvature radius. Every cut marked by the dilaton or the matter stays where it is.

For the scalar field in the vacuum of the strip, every such entanglement is one function of a cross ratio ([field](field/README.md)). Across a cut of one ray it reads only the width of the cutoff, because a symmetry of the vacuum carries any cut to any other. Between the two rays of the diamond it needs no cut and no cutoff: the reading is half the logarithm of the odds of their cross ratio, and their mutual information increases strictly with it, from $(u_*/L)^4/60$ to about a third of the reading. A solution with a sharp gain holds that number fixed, so it is not the vacuum of one spacetime at two readings. The entanglement alone behaves the same way. The logarithmic negativity of the two rays is the same in every frame that respects the rays, is positive at every size computed, and rises with the reading: $5\times10^{-7}$ nats at $w=L$, $0.26$ at $8L$, $0.95$ at $16L$. It is far smaller than the mutual information for a small diamond and about two thirds as large for a large one. A [page with moving pictures](field/explainer.html) explains this part for readers outside the subject.

That calculation takes the diamond as given and computes the entanglement from it, so it cannot say which of the two accounts for the other. A [test on one fixed diamond](apart/README.md) changes the state and holds each in turn. A wave added to the field raises the dilaton and leaves every entanglement number where it was. A family of squeezed states with waves has one energy at every point of the strip, and so one source for the dilaton, while the mutual information of the rays runs from 0.064 to 0.164 nats and the negativity from 0.021 to 0.077. A state can also be chosen so that the rays of each diamond are as the lowest state has them at any other reading, in order. What every state shares is that the entanglement cannot fall as the diamond grows, which is the nesting of the rays. The two are tied for states reached from the lowest state by relabelling the line: there the entropy of an interval gives the energy, $\Delta T=S''+6S'^2$ in the affine label, and a wave breaks the formula by its own energy. So within one spacetime the entanglement of the rays records the nesting and the state. It does not fix the clock, and the clock does not fix it. The gain constraint is not imposed in that test.

A [further test](sharp/README.md) keeps the gain constraint and gives up the one spacetime. The constraint holds the entanglement of the two rays fixed at every reading. The corrections the quantum field adds to it are numbers: nothing between the three rules of the JT note, and a nonzero number for the source paper's labels, which changes a solution by a phase. A solution exists as a state of the field. It is one picture enlarged, the lowest state of a strip whose radius grows with the diamond. Placed in one spacetime it has no energy on the rays and a least energy beside them, zero at the reading where it was built and 5.0 units at $6L$ for a solution built at $4L$. On a finite set of modes the rise of the field note cannot come from any rule on the two rays alone, with or without an interaction between them, because in one spacetime the entropy of the pair falls while each ray stays as it was. It needs an exchange with the field in the wedges beside the rays, and the constraint has no such term. So in this model the rising entanglement reflects how the diamonds sit in one spacetime. The constraint is satisfied without it.

The [remaining test](rebuild/README.md) runs the calculation backwards. It is given a state and a list of regions with no positions, turns the mutual information of each pair into an apparent cross ratio, and asks whether the pairs fit one arrangement of the points. In the lowest state they do, and the arrangement is the true one: thirty pairs of six points agree to within the error of the calculation. In a relabelled lowest state they also do, but on the relabelled arrangement, so the reading they give is $-0.06$ or $+0.42$ in two cases where the diamond reads $+0.16$. With quanta in one mode, a squeezed mode or a warm circle they fit no arrangement, and the readings from the rays, from the wedges and from pieces of the rays differ by 0.09 already at a hundredth of a quantum. Between neighbouring points the demand is Liouville's equation for the two-point kernel. Relabelled states satisfy it, and $N$ quanta in the first mode miss it at the opposite point by $16N(1+2N)/(1+8N)$. So the entanglement of pairs of regions carries a reading only when the state is the lowest state of some labelling, and then it reports that labelling. It reports the diamond only in the lowest state itself.

## Prior work

A separate note, [Are the three theorems already in the literature?](prior/README.md), gives the nearest statements found for each main result, with quotations checked against the papers. In short:

- Albrecht and Iglesias, [arXiv:0708.2743](https://arxiv.org/abs/0708.2743), found that the choice of clock leaves the history open. Row two is that ambiguity for frames that keep a dial.
- Marletto and Vedral, [arXiv:1610.04773](https://arxiv.org/abs/1610.04773), answered that requiring no interaction selects one split for a given total Hamiltonian and state. The claim is for ideal clocks and arbitrary unitaries. They also use the entanglement between two parts of the rest, for the arrow of time.
- Stoica, [arXiv:2604.21805](https://arxiv.org/abs/2604.21805), shows the answer fails for ideal clocks: the frame $\exp(iT_c\otimes H_r)$ removes the system's dynamics, and any two ideal clock systems of equal dimension are unitarily equivalent. Its Theorem 1 says the same of finite clocks that tick round a circle, for the tick and the solutions, and holds that an energy operator for such a clock "is extra branch data". That agrees with statement 1 under [What this says about emergence](#what-this-says-about-emergence) and with the wrap term. The uniqueness theorem is statement 2, which takes the energy operator as given. Its first version has an eight-level spectrum that splits in three ways, like the six-level example here. A second preprint, [arXiv:2608.16732](https://arxiv.org/abs/2608.16732), shows the time observable conjugate to a clock energy is not unique.
- The freezing frame is older than that paper: Höhn and Vanrietvelde, [arXiv:1810.04153](https://arxiv.org/abs/1810.04153); Höhn, Smith and Lock, [arXiv:1912.00033](https://arxiv.org/abs/1912.00033), Lemma 2; Rijavec, [arXiv:2204.11740](https://arxiv.org/abs/2204.11740). Rijavec's Appendix A.2 is the nearest statement to the uniqueness theorem: on an ideal clock, a frame of this form that keeps frozen states frozen is one unitary times a phase.
- The classification of laws on a closed dial by their loop product is Theorem III.1 of Churilov, [arXiv:2608.05748](https://arxiv.org/abs/2608.05748). That the generator of a finite history is fixed only modulo $N$ is in Boette, Rossignoli, Gigena and Cerezo, [arXiv:1512.07313](https://arxiv.org/abs/1512.07313). The sufficient half of the loop test, for products equal to one, is in Bausch and Crosson, [arXiv:1609.08571](https://arxiv.org/abs/1609.08571).
- Group averaging, the three faces of relational dynamics and their link to error correction are standard: Höhn, Smith and Lock, [arXiv:1912.00033](https://arxiv.org/abs/1912.00033); Höhn, Krumm and Müller, [arXiv:2107.07545](https://arxiv.org/abs/2107.07545); Carrozza, Chatwin-Davies, Höhn and Mele, [arXiv:2412.15317](https://arxiv.org/abs/2412.15317). The [code](code/README.md) folder is mostly a finite restatement of that structure, kept for the neutrality test.
- For a division into parts the ingredients are textbook facts about entanglement under operations on separate parts. Page, [arXiv:gr-qc/9303020](https://arxiv.org/abs/gr-qc/9303020), computed the entropy of each of two coupled spins at each reading of a clock. Höhn, Kotecha and Mele, [arXiv:2308.09131](https://arxiv.org/abs/2308.09131), give the condition for the entanglement spectrum to agree under a change of reference system, which is a different operation from a frame here. The [parts](parts/README.md) note lists further sources, among them Makhlin, [arXiv:quant-ph/0002045](https://arxiv.org/abs/quant-ph/0002045), and Cotler, Penington and Ranard, [arXiv:1702.06142](https://arxiv.org/abs/1702.06142).
- The content that orders the readings is Zanardi's operator entanglement, [arXiv:quant-ph/0010074](https://arxiv.org/abs/quant-ph/0010074), times a constant. The condition of equal halves is the midpoint relation of a group regarded as a symmetric space, which goes back to Loos.
- The vanishing of two readings in succession is a form of Kuchař's objection, in "Time and interpretations of quantum gravity", Int. J. Mod. Phys. D 20, 3 (2011). That a split into subsystems is fixed by the accessible observables is from Zanardi, Lidar and Lloyd, [arXiv:quant-ph/0308043](https://arxiv.org/abs/quant-ph/0308043).

## What is machine-checked

Twenty-eight Lean files state and prove 402 audited declarations under Lean 4.24.0 and Mathlib, with standard axioms only. Thirteen scripts repeat the main claims in exact arithmetic, including every pair of frames over the field with three elements, on two readings and a two-level system, for the uniqueness theorem and its converse. Four more scripts work in floating point. The first evaluates the mutual information of the scalar field, checks the quoted formula against a direct calculation, and computes the negativity of the two rays from up to 96 modes on each. The second tabulates the states of the test that separates the entanglement from the dilaton. The third puts a solution of the gain constraint beside the lowest state of one spacetime and computes the energy it costs there. The fourth rebuilds readings from the mutual information of pairs of regions, in the lowest state, in relabelled states and in disturbed ones.

The following are written arguments or calculations only.

- Every stationary unit vector is carried to every other by a unitary that commutes with the constraint. Lean has the unit sphere statement and the example. The extension by the identity outside the solutions is not formalized.
- A space of physical vectors with a neutral dial is fixed up to frames by its dimension and its reading weights.
- The passage from the ring identity `derivative` to $-i\,\partial_\tau$ on functions, including all questions of domain.
- That the level-raising frame keeps the dial of phase states. The script checks that it commutes with the level shift. Lean covers the arithmetic of the levels.
- The closed form of the ideal finite clock's matrix elements beyond the sizes the script checks.
- That the entanglement spectrum is the complete invariant for two parts (the Schmidt decomposition), and that the frame freezing an ideal clock acts on each part separately only when the parts do not interact. Lean has the invariance, the example and the algebraic step `parts_only`.
- For the JT cuts: that the inner product used is the hyperbolic cosine of the distance, that every label of the source paper falls strictly as the diamond widens (Lean has the midpoint, the script eleven labels at seven widths), and the entries of the table of rules beyond its first row and second column.
- For the field: the two-point function of the strip, the formula for the mutual information of two intervals (quoted, and checked in floating point for cross ratios from 0.01 to 0.9), that it increases with the cross ratio, and what is drawn from it about the clock proposal. Lean has the cross ratios and nothing about fields or entropies.
- For the negativity: every number, which is a lower bound from finitely many modes extrapolated in the number of modes, with no closed formula behind it; that the negativity cannot rise under operations on the parts separately (quoted); and the fits for small and large diamonds. Lean has the invariance of the partial transpose's spectrum under frames that respect the parts, the step from reversed commutators to reflected covariance, and two examples.
- For the test that separates the entanglement from the dilaton: that a relabelling of the circle acts on the lowest state by a unitary carrying each arc to its image, the entropy of an interval in a relabelled state (both quoted), that the dilaton's source is the mean energy, that any smooth increasing change of the readings on a closed range comes from some state, and that entanglement cannot fall when regions grow (quoted). Lean has the shift, the Schwarzian identities, the derivatives of the entropy formula, the two families and the rise of the dilaton.
- For the order of the readings: that no rule orders the readings of the JT clock with a sharp gain by its matter, that the content returns beyond the range, and the picture of a reading as a division of the space of solutions. Lean has both directions of the interaction theorem for two parts of any finite sizes, the version for one solution, the condition for a direction and the three-axis control.
- For the constraint with the field: that the gain is the momentum of the reading at fixed fractions (the review's identity, an input), that a relabelling acts by a unitary and adds a Schwarzian to the stress (quoted), that the trace of the stress shifts the dilaton by a constant, that the join of constant Schwarzian costs the least energy, and the reading of the wedges as a third system. Lean has the theorem for two rays and a third system of any finite sizes, the rule on the rays alone, the exchange, the number the paper's labels add, the map that keeps fractions, the enlarged kernel, and the identities the two energies are built from.
- For the rebuilding of the reading: that a relabelling carries the state of two regions to that of their images (quoted, and computed for two labels), the law for the mutual information of two short arcs (computed), that Liouville's equation has no other local solutions (quoted from memory), that no other way of turning mutual information into a cross ratio helps, and that a wave changes nothing. Lean has the relations of cross ratios, the three readings of one diamond, Liouville's equation for the kernel of any label, the uniform solutions, and the amount by which quanta in the first mode miss it.
- For the line of readings: that $e^{-ik\cdot X}\varphi$ solves the constraints with a clock for each, that descriptions without jumps exist, and everything said about general relativity. Lean has the topology, the count and its example, and the law with its converse.
- Every statement of physical interpretation.

## Directions not developed

- **Constraints that do not commute, and infinitely many of them.** The [line](line/README.md) study settles which commuting constraints on two finite parts put their readings in a line. General relativity has a constraint at every point of space, and they do not commute. Whether the count of independent interactions still decides is the main gap between these results and a statement about our universe. So are parts of infinite size, where the range might have no end, and how many readings can be ordered at a given accuracy.
- **Where the clock and the parts come from.** Every positive result here takes both as given.
- **Stability.** If a frame keeps the constraint free only up to a small error, how far can it vary between readings? The block equation suggests a bound in terms of the error divided by the clock matrix element, which grows as the dial is refined. Not proved.
- **Clocks bounded below.** With levels $0,1,2,\dots$ the level-raising map is an isometry that is not onto. Whether uniqueness survives for such clocks is open and bears on real clocks.
- **Interacting clocks.** The loop product is a curvature. A perturbative version would say how much interaction a clock can have before no frame frees it.
- **Thermal time.** A state-dependent flow is a rival source of persistence. It needs the same split into clock and system, so the same classification applies before it starts.
- **Typical constraints.** For $N$ clock levels and $n$ system levels with a fixed labelling, spectra that split fill a set of codimension $(N-1)(n-1)$. A generic constraint has no free clock in any frame.
- **Which cut bounds an observer in the JT clock.** The theory marks cuts that move against still matter and cuts that do not ([cuts](cut/README.md)). Which kind limits what an observer can reach is not decided by the minimal theory. For the scalar field in its vacuum the answer depends only on the width of the buffer in the parameter of the vacuum's flow ([field](field/README.md)). Whether the relabelling between the two kinds of cut is a unitary on the field in the paper's own state is open.
- **The two rays beyond the negativity.** The field note now has the negativity of the two rays by numbers. Open are a closed formula for it, its growth for wide diamonds (the numbers approach $1/8$ for each unit of $w/L$ and do not reach it), the rate of its fall for small ones, and the relative entropy between a sharp-gain solution and the vacuum at a second reading.
- **A constraint with a third party.** The gain constraint holds the entanglement of the rays fixed, and the rise needs an exchange with the field beside the rays ([sharp](sharp/README.md)). Open are whether any constraint of the theory keeps the field beyond the two rays, so that its solutions could carry a rise, and a lower bound on the energy a solution costs in one spacetime that holds for all states and not only relabelled ones.
- **Rebuilding the reading by other means.** Pairs of regions rebuild a reading only in relabelled lowest states ([rebuild](rebuild/README.md)). Open are a proof that no other Gaussian state passes, which needs the step from Liouville's local solutions to the whole circle, the same test with the negativity or the modular flow of a region in place of the mutual information, and states that are not Gaussian.
- **Other walls and other states.** The two-ray result is for reflecting walls and the lowest state. Walls that let waves through, and the paper's pure state on the diamond, are open. So is the effect of the vacuum's stress on the dilaton.
- **More than two parts, and mixed states.** The invariants of several parts under operations on each are not completely known. The spectrum of every group of parts is among them.
- **A JT clock with an edge.** The [JT application](jt/README.md) shows the gain and the corner slope are told apart only by a lowest gain level or discrete readings. Whether the gravitational theory supplies either is open.

## Verification

```
python3 verify.py
```

This needs Lean 4.24.0 on `PATH`, or `LEAN` set to its executable, and the compiled Mathlib from `papers/cycle-obstruction/formal`. It compiles every Lean file with `--trust=0 -DwarningAsError=true`, rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`, and runs the seventeen scripts. The last run is in [verification.txt](verification.txt).

| Folder | Contents |
|---|---|
| [gauge](gauge/README.md) | What frames can and cannot change when no clock energy is given |
| [rigidity](rigidity/README.md) | The uniqueness theorem, its failure for ideal clocks, the loop test |
| [code](code/README.md) | The physical projector as a propagator and the neutrality test |
| [spectrum](spectrum/README.md) | What the spectrum of the constraint decides |
| [jt](jt/README.md) | The loop test applied to the JT clock |
| [parts](parts/README.md) | What a division of the rest into parts fixes |
| [cut](cut/README.md) | Which divisions the JT theory supplies and which of them its frames break |
| [field](field/README.md) | The mutual information of the scalar field across a cut and between the two rays, and the negativity of the two rays |
| [apart](apart/README.md) | Whether the entanglement of the two rays and the dilaton can be changed separately on one diamond |
| [order](order/README.md) | When the readings of a clock have an order that nobody put in, and when they have a direction |
| [line](line/README.md) | Which constraints put their readings in a line, and when a line obeys Schrödinger's equation |
| [sharp](sharp/README.md) | Whether the gain constraint with the quantum field makes the entanglement of the two rays rise, and what its solutions cost in one spacetime |
| [rebuild](rebuild/README.md) | Whether the reading can be rebuilt from the entanglement of pairs of regions with no shape given |
| [prior](prior/README.md) | Whether the three main theorems are already in the literature |
