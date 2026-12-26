# Are the three theorems already in the literature?

26 December 2026 · Research notes · Unreviewed · A reading of the literature, with no new mathematics

**No paper found states any of the three as a theorem, and each has nearer neighbours than the study had cited.** The finite uniqueness theorem has the same conclusion as an appendix of Rijavec (2022), reached there for an ideal clock from a different hypothesis. The nearest paper on the subject, by Stoica (2026), holds that a finite clock that ticks round a circle does not come with an energy operator, and on that reading the theorem's hypothesis is not available. The invariance of the entanglement between parts is a short step from textbook facts, and Page computed the quantity itself in 1993. The quantity that orders the readings is Zanardi's operator entanglement of 2001 up to a constant. The statement that the readings have an order exactly when the parts interact was not found. The mathematical core of the last result, that equal halves force a law $e^{-i\tau X}$, is the classical theory of midpoints in a group.

Part of [Which part of a quantum clock fixes the history?](../README.md)

## How the check was done

1. Three searches were run, one for each result, by AI research agents that started from the statement of the result and a list of candidate papers and nothing else. They searched the web, downloaded papers from arXiv and reported quotations.
2. Every quotation in this note was then matched, character for character apart from line breaks and mathematical markup, against the downloaded text of the paper: arXiv's HTML, the ar5iv conversion, or the PDF for two papers.
3. For the papers that decide a verdict the passage around the quotation was read for this note.

The last column of each table says which of these was done.

| Mark | Meaning |
|---|---|
| passage | The quotation was matched and the passage around it was read for this note. |
| quote | The quotation was matched. The section was read by the search and not again for this note. |
| abstract | Only the abstract was read. |
| memory | Recalled, not fetched. |

No paper was read from cover to cover for this note. There was no citation index, so the lists of papers that cite Marletto and Vedral or Stoica were not gone through. "Not found" means not found by these searches.

## Verdicts

| Result | Verdict | Nearest statement in print | What is left after it |
|---|---|---|---|
| 1. A finite clock without interaction fixes the system's law ([rigidity](../rigidity/README.md)) | No equivalent statement found. Partial overlap. | Rijavec, Appendix A.2: a frame of the same form that keeps frozen states frozen is one unitary times a phase. Ideal clock, hypothesis on states. | The statement about the constraint as an operator, for a clock energy whose matrix elements connect the readings. |
| 2. A division into parts fixes the entanglement at each reading ([parts](../parts/README.md)) | No equivalent statement found. Every ingredient is in print and the step from them is short. | Page 1993 computes the quantity. Marletto and Vedral use its growth for the arrow of time. Höhn, Kotecha and Mele give an invariance criterion for a different kind of frame change. | The statement for frames at a fixed clock, ideal clocks included, as the answer to the frame that freezes them. |
| 2a. The freezing frame respects the parts exactly when they do not interact | Follows directly from statements in print. | Bennett and coauthors: terms on single parts are removed "by undoing them with local unitaries". | The converse, which is elementary. |
| 3a. The readings have an order exactly when the parts interact ([order](../order/README.md)) | No equivalent statement found. The invariant and the method of ordering are both known. | Zanardi 2001 for the invariant. Briggs and Rost for a remark that without interaction time dependence "can be transformed away". | The equivalence, for readings without names and a separate frame at each one. The condition for a direction on a whole dial. |
| 3b. A line of readings exactly when there is one independent interaction ([line](../line/README.md)) | No equivalent statement found. | Dittrich: one clock is needed for each constraint. Petrat and Tumulka: a theorem that ties several times to interaction, in a different setting. | The count of interactions and the exclusion of every steady rule when it exceeds one. |
| 3c. A line with equal halves obeys Schrödinger's equation ([line](../line/README.md)) | The mathematical core is classical. Its use for a timeless constraint was not found. | Loos's midpoints in a group viewed as a symmetric space. | The application: the parameter and the equation come out of a condition on the constraint. |

The three search runs put their own confidence that no equivalent statement exists at about two in three for results 1, 2 and 3a, and a little lower for 3b and 3c. That is a judgment about a search and not a measurement.

## 1. The finite uniqueness theorem

The theorem: if a frame $W=\sum_k|k\rangle\langle k|\otimes g_k$ carries one constraint without interaction to another, and the matrix elements of the clock energy connect all readings of the dial, then $g_k=c_kg$ and $s'=gsg^{-1}+$ constant.

| Source | What it states | Relation to the theorem | Read |
|---|---|---|---|
| Rijavec, [arXiv:2204.11740](https://arxiv.org/abs/2204.11740), Appendix A.2 | For $W=\int dt\,A(t)\otimes|t\rangle\langle t|$ on an ideal clock, if $W$ keeps the Heisenberg state independent of the reading for every initial state of the system, then $A(t)=e^{-i\phi(0,t)}A(0)$, "which is a local unitary". | The same kind of frame and the same conclusion. The hypothesis is about states and the clock is ideal. The theorem's hypothesis is about the constraint operator on a finite dial, and its conclusion includes the system's law. | passage |
| Stoica, [arXiv:2604.21805](https://arxiv.org/abs/2604.21805) version 2, Theorem 1 and Example 1 | Two finite clock systems of equal sizes whose step is $X_n\otimes U_r$ with $U_r^n=1$ are unitarily equivalent, histories included. A controlled flip carries $\sigma_x\otimes\sigma_x$ to $\sigma_x\otimes 1$: "Thus both evolution laws are noninteracting, but the ambiguity remains." | The opposite conclusion for finite clocks, about the step and the solutions. See the paragraph below the table. | passage |
| The same, Section VI, and version 1, Remark 1 | With equal total and clock spectra, "In finite dimension" the spectra of the two rest Hamiltonians are equal. Version 1: "The only real constraint we can derive in finite dimension is that the possible spectra" of clock and rest "are limited once the spectrum" of the total "is specified". | The spectral half of the theorem's conclusion, stated without proof. It is the cancellation law of the [spectrum](../spectrum/README.md) note. | passage |
| Marletto and Vedral, [arXiv:1610.04773](https://arxiv.org/abs/1610.04773) | For a fixed total Hamiltonian and state, a division into a good clock and the rest that gives unitary evolution, if it exists, "must be unique". The paper confines itself "to the ideal case". The step is that a new division has an interaction term "because the transformation to the new TPS is generated by a non-local unitary transformation". | A claim of uniqueness for ideal clocks and arbitrary unitaries. It is not a finite theorem and has no dial. Version 1 of Stoica's paper names that step as the place where the argument fails. | passage |
| Churilov, [arXiv:2608.05748](https://arxiv.org/abs/2608.05748), Warning VII.4 | A change with an independent unitary $G_t$ at each reading "is not an exact symmetry of the history code unless" the $G_t$ are copies of one unitary carried along the history. | Rigidity of the symmetries of one set of histories. It does not compare two constraints without interaction. | passage |
| Höhn, Smith and Lock, [arXiv:1912.00033](https://arxiv.org/abs/1912.00033), Lemma 2 and Appendix A | The trivialization map "trivializes the constraint to the clock degrees of freedom". The appendix repeats Marletto and Vedral: "then this factorization is unique". | The frame that freezes an ideal clock, in 2019. No uniqueness statement for the map itself. | passage |

**The two finite statements do not contradict each other, and the difference is the whole content of the theorem.** Stoica's Theorem 1 is about the tick of a finite clock and the solutions. The theorem here is about the energy operator. After his example Stoica notes that $\sigma_x\otimes1+1\otimes\sigma_x$ and $\sigma_x\otimes 1$ "have different spectra" and are not equivalent, and holds that a Hamiltonian for a finite clock that ticks round a circle "is extra branch data not fixed by the finite cyclic PW system". The study says the same in its own words: the main note's first statement about emergence is his Theorem 1, the wrap term of the [rigidity](../rigidity/README.md) note vanishes on every solution, and the theorem is listed there as holding only "if the constraint is physical away from its solutions". So the check leaves the theorem as it was and sharpens its caveat. The nearest paper argues that the hypothesis is not given for such clocks.

**Smaller results in the same notes.**

| In the study | Status | Source |
|---|---|---|
| Two laws on a closed dial are related by a frame exactly when their loop products are conjugate ([gauge](../gauge/README.md) `classification`) | Stated in the literature. | Churilov, Theorem III.1 (August 2026): "two cyclic protocols are gauge equivalent if and only if their monodromies are unitarily conjugate", and "All local link data can be gauged away; the sole obstruction is the holonomy around the cycle." It is also the standard description of a connection on a circle. Passage read. |
| The frame $e^{i\tau s}$ that freezes an ideal clock | In the literature before the paper the study credited. | Höhn and Vanrietvelde, [arXiv:1810.04153](https://arxiv.org/abs/1810.04153) ("Define the trivialization unitary"); Höhn, Smith and Lock, Lemma 2; Rijavec, equation 11, who notes it is "the same as the “trivialisation map”" up to a phase and a constant. Stoica's Proposition 2 uses it to remove the rest's Hamiltonian. |
| The freezing frame fails at finite size by a term that vanishes on solutions (`raised`, `same_physical`) | The fact is known. The explicit term was not found. | Boette, Rossignoli, Gigena and Cerezo, [arXiv:1512.07313](https://arxiv.org/abs/1512.07313): the generator of a finite history "is actually defined just modulo $N$". Chataignier, Höhn, Lock and Mele, [arXiv:2409.06479](https://arxiv.org/abs/2409.06479), for periodic clocks: the map "(weakly) trivialises the constraint" and "this inverse relation only holds for physical states". Passage read for the first, quote for the second. |
| The loop test (`obstruction`) | Partly in print. | Bausch and Crosson, [arXiv:1609.08571](https://arxiv.org/abs/1609.08571): a Hamiltonian with a unitary on each link "is called simple if the product of unitaries around any loop is the identity", and then one unitary removes them all. That is the sufficient direction for products equal to one. The necessary direction for products equal to a number, and the complete condition `freed_iff`, were not found. Passage read. |
| One spectrum splits into clock and system in two ways (`two_ways`) | Known. | Stoica, version 1: "there may be other distinct noninteracting decompositions of the same Hamiltonian", with eight levels $0,1,1,2,2,3,3,4$ split three ways. Loizeau and Sels, [arXiv:2409.01391](https://arxiv.org/abs/2409.01391): "decomposing a system into subsystems is equivalent to decomposing a spectrum into other spectra". The rectangle rule was not found and is elementary. Passage read for the first, quote for the second. |

**What is left.** The statement at the level of operators, the condition that the clock energy connect the readings, and the loop product as a necessary test. The mathematics is the fact that a change of gauge which keeps a connection with numbers on its links is constant on a connected graph. A specialist would probably call it elementary.

## 2. A division into parts

The result: if only frames $g_k=a_k\otimes b_k$ are permitted, the entanglement spectrum between the parts at each reading is the same in every description and is the complete invariant, so a history in which it changes cannot be described as static, whatever the clock.

| Source | What it states | Relation | Read |
|---|---|---|---|
| Page, [arXiv:gr-qc/9303020](https://arxiv.org/abs/gr-qc/9303020) | A clock spin and two coupled spins. At clock reading $T$ the two spins are in "a pure state which does not factorize between the last two spins", and each has eigenvalues $\cos^2\frac T2$, $\sin^2\frac T2$. | The quantity of the parts note, computed at each reading, thirty years earlier. Nothing about invariance. | passage |
| Marletto and Vedral, [arXiv:1610.04773](https://arxiv.org/abs/1610.04773) | With the rest made of an observer and an observed system: "The arrow of time can now be specified by the increase in entanglement between the observer and the observed". It "has to be imposed by a separate postulate". | The same quantity in the same setting, used as a quantity that grows. Not used as an invariant under frames. | passage |
| Höhn, Kotecha and Mele, [arXiv:2308.09131](https://arxiv.org/abs/2308.09131), Corollary 5.1 | Under a change from one reference system to another, "the entanglement spectrum agrees in both QRF perspectives, if and only if the global state lies in a TPS-invariant" subalgebra. Also: such changes "can map free Hamiltonians into interacting ones and vice versa". | An invariance criterion for the same quantity under a different operation: replacing the reference system. It is proved for ideal frames of "finite abelian groups" and systems "subject to a true Hamiltonian", with clocks left to a footnote. The criterion depends on the state. The parts note holds the clock and the division fixed and varies the description. | passage |
| Ali Ahmad, Galley, Höhn, Lock and Smith, [arXiv:2103.01232](https://arxiv.org/abs/2103.01232) | Different reference systems give "a gauge-invariant, frame-dependent notion of subsystems and entanglement". "For simplicity, we do not consider interactions between the subsystems". | It agrees with the parts note and limits it: the invariant is relative to one clock and one division. Under a change of clock the division itself changes. | passage |
| Schwindt, [arXiv:1210.8447](https://arxiv.org/abs/1210.8447) | For ordinary evolution: "There is always a more appropriate factorization available in which subsystems don’t interact and nothing happens at all", so "one has to provide a distinguished factorization of the Hilbert space". | The same moral without a clock: with the division free nothing happens, and a fixed division is what gives change a meaning. No list of invariants. | quote |
| Stoica, [arXiv:2604.21805](https://arxiv.org/abs/2604.21805) version 2, Section VII | "To resolve the ambiguity, we can require the transformations of the PW system" to "preserve additional structures", there a set of named observables. | The same remedy in general form. A division into parts, product frames and an entanglement invariant are not mentioned. | passage |
| Rijavec, [arXiv:2204.11740](https://arxiv.org/abs/2204.11740) | "The SP-HP transformation simply moves the entanglement from the state of the universe to the observables." | About the entanglement between clock and system, not between parts of the system. | quote |
| Headrick, [arXiv:1907.08126](https://arxiv.org/abs/1907.08126) | In the Heisenberg picture "the state doesn’t evolve, so how can it become entangled?" | The usual answer, that the division moves instead, is the textbook form of consequence (i). | quote |
| Bennett and coauthors, [arXiv:quant-ph/0107035](https://arxiv.org/abs/quant-ph/0107035) | "Local Hamiltonians are irrelevant": terms on one part are removed "by undoing them with local unitaries". | Gives one direction of 2a. | quote |
| Albertini and D'Alessandro, [arXiv:quant-ph/0106128](https://arxiv.org/abs/quant-ph/0106128), Section 4 | "The system is pure state controllable if and only if" its Lie algebra is one of a short list. | Confirms the list of groups that the parts note recalled from memory for the case in which nothing but the weights survives. | quote |

Also checked by search of the text, with nothing on the invariant: Albrecht and Iglesias 0708.2743, Giovannetti, Lloyd and Maccone 1504.04215, Moreva and coauthors 1310.4691, Boette and coauthors 1512.07313 and 1806.00956, Castro-Ruiz and coauthors 1908.10165, Höhn, Smith and Lock 1912.00033, Carroll and Singh 2005.12938, Giacomini, Castro-Ruiz and Brukner 1712.07207, Castro-Ruiz and Oreshkov 2110.13199. Tegmark 1401.1219 and Foreman 1609.03654 each have one sentence of Schwindt's kind.

**What is left.** That the product frames at a fixed clock leave exactly the Schmidt spectrum at each reading, and that this is what stops the freezing frame, for ideal clocks too. A specialist would probably call it a corollary. The general form for a group of frames is elementary group theory and was not found stated.

**One limit the reading adds.** Höhn, Kotecha and Mele define a division up to unitaries on the parts "and permutations of subsystem factors with equal dimension". If renaming the parts is allowed in that way, the exchange of two equal parts counts as respecting the division, and the law in the parts note that exchanges them can be stopped. The invariants are unchanged.

## 3. The order of the readings, the line and the law

### 3a. An order exactly when the parts interact

**The content of a block is Zanardi's operator entanglement.** The order note defines the content of a block $U$ as the sum of $|{\rm minor}|^2$ over all two-by-two minors of the block written with one part's indices as rows and the other's as columns, $R$. By the Cauchy and Binet identity that sum is $2[(\operatorname{tr}RR^\dagger)^2-\operatorname{tr}(RR^\dagger)^2]$. For a unitary on a space of dimension $D$ this is

$$\text{content}(U)=2D^2\,E(U),\qquad E(U)=1-\sum_k|\lambda_k|^4 ,$$

with $\lambda_k$ the coefficients of $U/\sqrt D$ as a sum of products. $E$ is the operator entanglement of Zanardi, [arXiv:quant-ph/0010074](https://arxiv.org/abs/quant-ph/0010074). That paper states that $E$ "is constant along the orbit of unitary elements" under operations on the parts at both ends, that its zero set "is the local equivalence class of the identity", and that $E(e^{i\theta\,\sigma_z\otimes\sigma_z})=\tfrac12\sin^2(2\theta)$. With $D=4$ the last gives $16\sin^2(2\theta)$, the closed form the order note proves in Lean. This derivation is a written argument. The identity was checked in exact arithmetic on twenty random matrices, in a scratch calculation that is not among the repository's scripts.

| Source | What it states | Relation | Read |
|---|---|---|---|
| Zanardi, as above | The invariant, its invariance, its zero set and the $ZZ$ example. | `content_local` and the example are in print. Time and order are not discussed. | passage |
| Nielsen and coauthors, [arXiv:quant-ph/0208077](https://arxiv.org/abs/quant-ph/0208077) | A unitary can create entanglement exactly when it "cannot be written as a product of local unitary operations". | The fact behind the step from zero content to no interaction. | quote |
| Briggs and Rost, Found. Phys. 31, 693 (2001), [reprint](https://www.pks.mpg.de/~rost/jmr-reprints/brro01.pdf) | In a derivation of the time-dependent equation for a system from the time-independent one for system and environment: "Note that this interaction, however small, is crucial, since were it zero then the time dependence can be transformed away". Time enters as the classical time of the environment: "It is at this level of approximation that time first enters quantum mechanics". | The nearest remark to the negative half. The interaction is between the system and its clock, inside an approximation, with time taken from a classical trajectory. No converse and no theorem. | passage |
| Gemsheim and Rost, [arXiv:2309.05159](https://arxiv.org/abs/2309.05159) | Time from a global energy eigenstate with the environment as clock. The derivation starts with "the interaction free case, $V=0$". The parameter "is only a label without physical meaning". | Time emerges there without interaction too, so there is no equivalence with interaction. The order is that of an assumed real parameter. | passage |
| Marletto and Vedral, [arXiv:1610.04773](https://arxiv.org/abs/1610.04773) | The postulate quoted in section 2. | The nearest precedent for ordering by the entanglement of one solution. A postulate about direction, with real labels assumed and no condition on interaction. | passage |
| Khoo, Tong, Wang and Wang, [arXiv:2406.13635](https://arxiv.org/abs/2406.13635) | Recovering the order of unlabelled data on a curve from pairwise similarities: the labels are "determined up to a reflection". | The method of the rule is classical seriation: a difference that grows with separation gives the order up to reversal. Robinson's 1951 paper on this is recalled and was not fetched. No quantum use was found. | passage |
| Zhang, Vala, Sastry and Whaley, [arXiv:quant-ph/0209120](https://arxiv.org/abs/quant-ph/0209120), equation 30 | For $\exp\{\frac i2(c_1XX+c_2YY+c_3ZZ)\}$, Makhlin's $G_1$ has imaginary part $\frac14\sin2c_1\sin2c_2\sin2c_3$, and for a Hamiltonian of that form "the trajectory on the 3-Torus is" $[c_1t,c_2t,c_3t]$. | Substituting gives the product of three sines in `sense_law`. The order note cited Makhlin and not this paper. | passage |
| Balakrishnan and Sankaranarayanan, [arXiv:1005.2467](https://arxiv.org/abs/1005.2467); Makhlin, [arXiv:quant-ph/0002045](https://arxiv.org/abs/quant-ph/0002045) | $G_1$ of a gate and of its inverse are complex conjugates. $G_2$ "is always a real number". | Together: a gate is equivalent to its inverse under operations on the parts exactly when the imaginary part of $G_1$ is zero. So the direction result for one block follows from statements in print. The first paper was read as a PDF whose formulas did not survive extraction, so it is not quoted. | passage |

**What is left.** The equivalence itself: readings without names and with a separate frame on the parts at each one can be ordered by some rule exactly when the parts interact. Also the condition $abc\neq0$ for a direction on a whole evenly spaced dial, of which only the single block was found.

### 3b. The count of independent interactions

| Source | What it states | Relation | Read |
|---|---|---|---|
| Dittrich, [arXiv:gr-qc/0411013](https://arxiv.org/abs/gr-qc/0411013) | Rovelli's partial and complete observables generalized "to an arbitrary number of gauge degrees of freedom". | Several constraints need several clocks. No count of interactions and no statement about order. | abstract |
| Calcinari and Gielen, [arXiv:2407.03432](https://arxiv.org/abs/2407.03432) | The Page and Wootters construction with "many independent gauge symmetries". "We will only be interested in the free theory, where interactions are ignored." | The setting of result 3b without the thing it counts. | quote |
| Petrat and Tumulka, [arXiv:1308.1065](https://arxiv.org/abs/1308.1065) | For wave functions with a time variable for each particle, "the presence of interaction potentials (given by multiplication operators) leads to inconsistency". | A theorem that ties several times to interaction. The setting differs: each particle has its own time and the equations must be consistent. Here the constraints commute by assumption. | abstract |
| Höhn and Vanrietvelde, [arXiv:1810.04153](https://arxiv.org/abs/1810.04153); Baumann and Lock, [arXiv:2603.08845](https://arxiv.org/abs/2603.08845) | The multiple choice problem for "a single Hamiltonian constraint"; "for multiple clocks, only the second approach gives a consistent picture regarding causal relations". | Several clocks, one constraint. No count and no statement of instability. | quote, abstract |

**What is left.** Counting combinations of the constraints that make the parts interact, modulo those that do not, and the statement that two or more exclude every steady rule. Kuchař's and Isham's reviews of many-fingered time were not read beyond search, so this is the weakest of the verdicts.

### 3c. Schrödinger's equation from equal halves

Condition 3 of the line note says that when $y$ is as far from $x$ as from $z$, the change from $x$ to $y$ equals the change from $y$ to $z$: $V_yV_x^{-1}=V_zV_y^{-1}$, that is

$$V_z=V_y\,V_x^{-1}\,V_y .$$

This is the midpoint relation of a group regarded as a symmetric space. Vogliaire, [arXiv:1303.5925](https://arxiv.org/abs/1303.5925), recalls the definitions: "Every Lie group $G$ is a symmetric space when endowed with the symmetries $s_gl=gl^{-1}g$", and "A point $z$ is said to be a midpoint of $x$ and $y$ if $s_zx=y$" (passage read). The notion is from Loos, *Symmetric Spaces* (1969). That the curves through the identity closed under these reflections are the one-parameter subgroups, and that halving with continuity gives an additive parameter, are classical facts recalled from memory and not fetched.

| Source | What it states | Relation | Read |
|---|---|---|---|
| Stone's theorem | A continuous one-parameter group of unitaries is $e^{-itX}$. | It starts from the additive parameter. Result 3c obtains it. | memory |
| Gemsheim and Rost, [arXiv:2309.05159](https://arxiv.org/abs/2309.05159) | Of the clock observable used to mark the parameter: "a good choice is one for which the relation between" the two "is simple, for example linear", an idea they credit to Poincaré. | The nearest remark in physics. A choice of convenience, with no condition on the constraint and no uniqueness. | passage |
| Albrecht and Iglesias, [arXiv:0805.4452](https://arxiv.org/abs/0805.4452) | "time independent Hamiltonians may quite generally be assumed for laws of physics that emerge in this picture". | The time can be chosen to make the law constant. No criterion for when and no midpoint condition. | abstract |
| Barbour, [arXiv:0903.3489](https://arxiv.org/abs/0903.3489) | "Duration and the behaviour of clocks emerge from a timeless law that governs change." | The classical programme of which this is a quantum instance. | abstract |

**What is left.** The application: a condition on a timeless constraint, stated without a time, from which the parameter, its uniqueness up to zero, unit and direction, and the equation follow. A mathematician would probably say the core is known.

## Corrections to the study's own notes

These were made in the same change as this note.

1. **The freezing frame was credited to the wrong paper.** The main note and the rigidity and parts notes called $e^{i\tau s}$ Stoica's frame. It is the trivialization map of Höhn and Vanrietvelde (2018) and of Höhn, Smith and Lock (2019), and Rijavec's change to the Heisenberg picture (2022). Stoica's use of it is the conclusion that an ideal clock fixes nothing about the law.
2. **Stoica's paper has two versions, and the study had read part of the second.** Version 1 has the material nearest to the spectrum note. Version 2 has a finite theorem that says the opposite of the uniqueness theorem for the step and the solutions. The main note now says how the two fit.
3. **Marletto and Vedral.** The parts note said they place time in the entanglement between the clock and the rest. They also use the entanglement between two parts of the rest, for the arrow of time. Their uniqueness claim is for ideal clocks.
4. **Uncited overlap.** Churilov's Theorem III.1 for the classification by loop products, Boette and coauthors for the generator modulo $N$, and Zanardi for the content.
5. **The product of three sines** is equation 30 of Zhang, Vala, Sastry and Whaley after a substitution.

## What this does and does not show

- It shows, for each result, the nearest statements that three searches found, with every quotation checked against the paper.
- It does not show that any result is new. A search that finds nothing proves nothing, and all three results are short steps from known facts, which is the kind of result most likely to be folklore or to sit in a paper under other words.
- It was not checked against the papers that cite Marletto and Vedral or Stoica, since no citation index was available. No reply to Stoica's 2026 preprints was found by search.
- Not fetched: Page and Wootters 1983, Wootters 1984, Albrecht 1995, Loos 1969, Robinson 1951, Eilenberg 1941, Kuchař's review, Gemsheim's thesis, and the mathematics of connection Laplacians on graphs, where the uniqueness theorem's core is most likely to be written down.
- Read by abstract only where marked. Three recent preprints that might bear on result 3a were seen by abstract only and are not cited here.
- The agents' reports are not in the repository. Their quotations are, wherever this note uses them.

## Sources

All arXiv papers were read as arXiv HTML or the ar5iv conversion unless noted. Dates of the 2026 preprints are those on the arXiv pages.

- Albertini and D'Alessandro, "Notions of controllability for quantum mechanical systems", [arXiv:quant-ph/0106128](https://arxiv.org/abs/quant-ph/0106128).
- Albrecht and Iglesias, "The clock ambiguity and the emergence of physical laws", [arXiv:0708.2743](https://arxiv.org/abs/0708.2743); "The clock ambiguity: implications and new developments", [arXiv:0805.4452](https://arxiv.org/abs/0805.4452).
- Ali Ahmad, Galley, Höhn, Lock and Smith, "Quantum relativity of subsystems", [arXiv:2103.01232](https://arxiv.org/abs/2103.01232).
- Balakrishnan and Sankaranarayanan, "Entangling power and local invariants of two-qubit gates", [arXiv:1005.2467](https://arxiv.org/abs/1005.2467). PDF.
- Barbour, "The nature of time", [arXiv:0903.3489](https://arxiv.org/abs/0903.3489).
- Baumann and Lock, "Time delocalization and causality across temporal quantum reference frames", [arXiv:2603.08845](https://arxiv.org/abs/2603.08845).
- Bausch and Crosson, "Analysis and limitations of modified circuit-to-Hamiltonian constructions", [arXiv:1609.08571](https://arxiv.org/abs/1609.08571).
- Bennett and coauthors, "Optimal simulation of two-qubit Hamiltonians using general local operations", [arXiv:quant-ph/0107035](https://arxiv.org/abs/quant-ph/0107035).
- Boette, Rossignoli, Gigena and Cerezo, "System-time entanglement in a discrete time model", [arXiv:1512.07313](https://arxiv.org/abs/1512.07313).
- Briggs and Rost, "On the derivation of the time-dependent equation of Schrödinger", Found. Phys. 31, 693 (2001). PDF from the second author's page.
- Calcinari and Gielen, "Relational dynamics and Page–Wootters formalism in group field theory", [arXiv:2407.03432](https://arxiv.org/abs/2407.03432).
- Chataignier, Höhn, Lock and Mele, "Relational dynamics with periodic clocks", [arXiv:2409.06479](https://arxiv.org/abs/2409.06479).
- Churilov, "Finite quantum histories: holonomy spectra, minimal clocks, and exact clock-change covariance", [arXiv:2608.05748](https://arxiv.org/abs/2608.05748), version 2 of 18 December 2026.
- Dittrich, "Partial and complete observables for Hamiltonian constrained systems", [arXiv:gr-qc/0411013](https://arxiv.org/abs/gr-qc/0411013).
- Gemsheim and Rost, "The emergence of time from quantum interaction with the environment", [arXiv:2309.05159](https://arxiv.org/abs/2309.05159).
- Headrick, "Lectures on entanglement entropy in field theory and holography", [arXiv:1907.08126](https://arxiv.org/abs/1907.08126).
- Höhn, Kotecha and Mele, "Quantum frame relativity of subsystems, correlations and thermodynamics", [arXiv:2308.09131](https://arxiv.org/abs/2308.09131).
- Höhn, Smith and Lock, "The trinity of relational quantum dynamics", [arXiv:1912.00033](https://arxiv.org/abs/1912.00033).
- Höhn and Vanrietvelde, "How to switch between relational quantum clocks", [arXiv:1810.04153](https://arxiv.org/abs/1810.04153).
- Khoo, Tong, Wang and Wang, "Permutation recovery on manifold data via spectral seriation", [arXiv:2406.13635](https://arxiv.org/abs/2406.13635).
- Loizeau and Sels, "Quantum mereology and subsystems from the spectrum", [arXiv:2409.01391](https://arxiv.org/abs/2409.01391).
- Makhlin, "Nonlocal properties of two-qubit gates and mixed states and optimization of quantum computations", [arXiv:quant-ph/0002045](https://arxiv.org/abs/quant-ph/0002045).
- Marletto and Vedral, "Evolution without evolution, and without ambiguities", [arXiv:1610.04773](https://arxiv.org/abs/1610.04773).
- Nielsen and coauthors, "Quantum dynamics as a physical resource", [arXiv:quant-ph/0208077](https://arxiv.org/abs/quant-ph/0208077).
- Page, "Clock time and entropy", [arXiv:gr-qc/9303020](https://arxiv.org/abs/gr-qc/9303020).
- Petrat and Tumulka, "Multi-time Schrödinger equations cannot contain interaction potentials", [arXiv:1308.1065](https://arxiv.org/abs/1308.1065).
- Rijavec, "Robustness of the Page-Wootters construction across different pictures, states of the universe and system-clock interactions", [arXiv:2204.11740](https://arxiv.org/abs/2204.11740).
- Schwindt, "Nothing happens in the Universe of the Everett Interpretation", [arXiv:1210.8447](https://arxiv.org/abs/1210.8447).
- Stoica, "The clock ambiguity problem: extended or extinguished?", [arXiv:2604.21805](https://arxiv.org/abs/2604.21805), version 2; version 1 is titled "The clock ambiguity is back with a vengeance", [arXiv:2604.21805v1](https://arxiv.org/abs/2604.21805v1).
- Vogliaire, "Strongly exponential symmetric spaces", [arXiv:1303.5925](https://arxiv.org/abs/1303.5925).
- Zanardi, "Entanglement of quantum evolutions", [arXiv:quant-ph/0010074](https://arxiv.org/abs/quant-ph/0010074).
- Zhang, Vala, Sastry and Whaley, "A geometric theory of non-local two-qubit operations", [arXiv:quant-ph/0209120](https://arxiv.org/abs/quant-ph/0209120).

## Files

| File | Contents |
|---|---|
| README.md | This note. There is no Lean file and no script, because nothing here is proved or computed. |
