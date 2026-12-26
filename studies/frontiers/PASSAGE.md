# Does giving a clock a cycle make its ticks permanent?

**A cycle can appear and both copies of its reading can still be undone.** The same four-state clock admits two ways of reading it. One gives a repeating four-step pattern. The other gives two independent switches. If the pattern itself makes something irreversible happen, undoing a reading should be harder in the first case. Ordinary quantum mechanics allows a perfect return in both.

Think of a dial with four marks and a pair of light switches. Moving one mark repeatedly visits all four positions. Repeating any one flip pattern on the switches takes you back after two tries. Both devices have four possible answers. Only the first has a single move that visits them all.

**Where we got stuck, precisely.** Even if we choose the reader independently, a joint measurement on the original stationary state can reproduce **every final probability** in this model. It does not need to go through the intermediate readings. A substitute restricted to the clock alone fails. The [fresh choice experiment](CONTACT.md) gives both models the same chance to send a message and tests stationarity of that very contact.

## What would count as passage?

There are three different claims here.

1. **Structure.** One rule can generate all four possible changes by repetition. Choosing a reader can supply this property.
2. **Permanence.** Once a readable copy exists, alternatives can never interfere again, even after every physical trace is reversed. The first claim does **not** imply this one. We give a counterexample and a way to put a number on a possible exception.
3. **Succession.** One event actually happens after another. Four possible readings in one state need never be visited in sequence. Even a surviving record could be a correlation present from the start. Our experiment assumes an order for the operations that write and reverse a record. It cannot use that order as evidence that time began.

The question we can test is narrower. Suppose that **only for the cycle**, the first readable record permanently removes interference between different labels with probability $p$. This is a deliberately specified alternative to unitary recording. No principle here requires such a trigger. Loss that is identical in both settings needs a separate bypass control.

## One preparation, two readers, three final tests

Pair two clock bits with two probe bits. A penalty for each mismatch gives a lowest energy subspace where the two strings match. Prepare an equal coherent sum of the four matched strings. Choose a reader independently of the source. Turn its four possible answers into labels 0 to 3. Copy the label to a blank memory and let a second witness copy **the memory**. The witness can read the answer without touching the clock.

Use fresh, randomly assigned trials for each test. Count every trial. Reading a copy into an uncontrolled notebook during a reversal run would change the experiment.

* **Inspect.** Check the records agree and verify the corresponding change on the probe. Each label occurs one quarter of the time. The histogram alone cannot tell the two laws apart.
* **Return.** Reverse the second copy, the first copy and the chosen reader. Test whether the full initial state has returned. Ideal recovery is 100%. Keeping just one untouched copy of the label lowers it to 25%. Reversing a physical copy requires access to it. Deleting a file is insufficient.
* **Compare against one fixed state.** At the point when both copies exist, test both preparations against the **same** coherent switch state. This catches a proposed rule that would identify the cycle by looking at the quantum state itself. The percentages in this test are different from the return percentages.

**The key distinction.** Being able to read a record is compatible with reversing its creation. Actually keeping a readable copy rules out perfect reversal in this experiment. No conscious observer is modeled. These are predictions and numerical checks, with no laboratory data.

## Can we rule out a stationary explanation?

**No, if the only evidence is the final output and a joint measurement is allowed.** Even a complete list of all the outcomes, for every possible input and every choice of test, is compatible with one family of direct measurements on the unchanged paired source. This is stronger than storing the right answers in advance. The source can be independent of the selected experiment.

**What if the source cannot see every choice?** In the [two-delivery experiment](LINK_RECORDS.md), each observer can act on a different link *before* the meters are prepared. Their choices are private. The same stationary source then has to account for both choices through fixed connections. With control over all those connections a stationary explanation can fail. This adds a physical restriction that the argument below does not impose.

To see how, let $s$ be the experiment we choose. Let $R_s(j,i)$ be its reader matrix. The label $j$ stands for three matching values of the clock, memory and witness. Let $T_s(y;j,i)$ be the amplitude from this recorded state with probe value $i$ to final result $y$. Include any discarded outputs in this index, so the columns of $T_s$ are orthonormal. Define the direct measurement row

$$
M_s(y,i)=\sum_j T_s(y;j,i) R_s(j,i).
$$

On the original matched pair $|i,i\rangle$ use this row. On mismatched pairs add separate outcomes, one for each mismatch. Column orthogonality of $T_s$ and the unit column norms of $R_s$ make this a complete measurement. Each effect is a row's outer product with its adjoint. It acts entirely within one energy sector and commutes with the mismatch penalty. Its amplitude on the original source is $\sum_i M_s(y,i)x_i$, exactly the one from the whole sequence. Summing probabilities over inaccessible outputs preserves equality. No rare outcome has been selected.

Lean proves the equality and completeness for a family indexed by a classical choice. One can implement the mathematical family as a single block-diagonal measurement controlled by an independent classical setting register. This standard way of moving a final measurement back to the input assumes access to the whole source and the chosen test. Commuting effects alone do not supply a local apparatus or a mechanism for choosing a setting.

**How much access makes a difference?** Compare the matched inputs with amplitudes $(1,1,1,1)/2$ and $(1,-1,1,-1)/2$. Either half in isolation has exactly the same state in both cases. Undo the reading and project onto the first input. The probabilities are 1 and 0. A fixed test of one half alone must miss by at least 50 percentage points on one of them. A fair coin attains that error.

Even a restriction to separate devices needs care. If communication and phase corrections are allowed, the clock side can always use the **same** reader, send its four-valued answer to the probe side and let that side correct the phases. The recovered probe carries the full logical input. Applying the direct rows there reproduces every final probability, with each answer contributing a quarter. This second construction uses a message and a prescribed order. It need not conserve energy locally.

This is a limit on what **final data** establish. An experiment that physically hands out records at intermediate stages and allows independent interventions imposes further constraints. To use them, specify who controls each operation, when the choices become available and what systems can communicate. Baking every future choice into a joint detector would then require justification.

[Complete stationary test](../../explainer/index.html#proof/ClockNetwork.PassageStatic.single_test) · [One-sided lower bound](../../explainer/index.html#proof/ClockNetwork.PassageStatic.local_gap) · [One message suffices](../../explainer/index.html#proof/ClockNetwork.PassageStatic.feedback)

## Can the state itself trigger permanence?

Call the switch preparation after copying $G$ and the cycle preparation $C$. Keep both copies and the probe in the calculation. The test asks whether the whole system passes a projection onto $G$. With the coherent implementations below, the cycle passes **62.5%** of the time. A completely dephased cycle passes **18.75%** of the time.

Assume **one fixed quantum process** can use the entire visible system, with no other clue about the setting. Require it to leave $G$ perfectly intact. It cannot reduce the cycle's chance of passing this test at all. A physical process cannot make these two nonorthogonal inputs more distinguishable in that way. This rules out selective dephasing of any positive strength under those assumptions.

Here is a precise version with a possible leak. Let $r$ be the inner product of two extra pure states that tell the process something about the chosen setting. The requested two outputs can be realized together exactly when

$$
7p \leq 10(1-|r|^2).
$$

For a full loss, the squared overlap of the extra states must be at most 0.30. Identical extra states have squared overlap 1. An ordinary classical switch can supply orthogonal states and bypass the obstruction completely. Even with imperfect preservation and no leak, the two probabilities $q_G,q_C$ of passing this **same** test obey $(q_G-q_C)^2\leq 3/8$. Thus $q_G\geq 0.80$ and $q_C\leq 0.1875$ together are impossible. The margin at that corner is tiny. Apply the inequality to error intervals before drawing a conclusion.

**Why the numbers work.** The four contributions to $\langle G|C\rangle$ are $1/4,(1+i)/8,1/4,(1+i)/8$. Squaring the sum gives $5/8$. Summing the squares of the magnitudes gives $3/16$. The proposed output passes with probability $t=5/8-7p/16$. Purify the process, retaining all its hidden outputs. A perfectly preserved grid has output $|G\rangle|u\rangle$. The cycle output projected onto $G$ has environment vector $y$ with squared norm $t$. Preservation of the input inner product requires

$$
\langle u|y\rangle = r\langle G|C\rangle .
$$

Cauchy–Schwarz gives the bound. Conversely, take a component of $u$ along $y$ to match that complex number and fill out the unit norm in a spare mode. The two input and output pairs now have identical Gram matrices. Sending one pair to the other preserves the norm of every linear combination, hence defines an isometry on their span. Extend on an orthonormal complement in a large enough output and discard the hidden system. Lean checks the overlap, the matching condition in both directions and the imperfect test. The last extension to a channel is this written argument for two input states.

**A control that changes the conclusion.** Put a minus sign on cycle records 2 and 3 before the test. This changes no conditional probe state, group law or label frequency. The two whole preparations are now orthogonal. A fixed apparatus can separate these two inputs and dephase just one. The constants belong to the specified coherent implementation. A claim about the clock law alone must survive this change of phases.

[Check the setting bound](../../explainer/index.html#proof/ClockNetwork.PassageFlag.sharp) · [Imperfect tests](../../explainer/index.html#proof/ClockNetwork.PassageFlag.robust) · [Phase control](../../explainer/index.html#proof/ClockNetwork.PassageFlag.phase_control)

## How much extra loss could the return test hide?

Now use a **different** test. Undo the correct preparation in each run. The disturbance between writing and undoing may act on the label and both records, with any private environment. It must be the same process in both arms and have no access to the probe, a setting flag or the source. Assume ideal preparation, controls and final projection, or account separately for their errors. The proposed extra dephasing acts at the recorded label just before the common disturbance.

Let $g$ be the switch return and $a$ the cycle return. Calibrate a third value $t$ by deliberately keeping an inaccessible label copy on switch trials. Then

$$
a=(1-p)g+pt,\qquad g/4\le t\le 1/4.
$$

Consequently the **exact range** of cycle returns at fixed $g,p$ is

$$
(1-3p/4)g \le a \le (1-p)g + p/4 .
$$

* Above a 25% switch return, every positive $p$ forces a drop. At or below 25% there is a single disturbance for which both returns agree for **every** $p$. Equality there cannot exclude a permanent rule.
* At $g=0.90$ and $a=0.75$ the compatible strengths are 22.22% to 23.08%. If a deliberate copy gives $t=0.24$, the fitted strength is $0.15/0.66$, about 22.73%. These are illustrative probabilities.
* With simultaneous absolute errors at most $e$, put $L=\max(0,g_{obs}-e)$ and $H=\min(1,g_{obs}+e)$. A fit exists exactly if $L\le H$, $(1-3p/4)L\le a_{obs}+e$ and $a_{obs}-e\le(1-p)H+p/4$. These are deterministic bounds. A sampling plan must justify the error budget.
* With the third calibration, use $(g_{obs}-a_{obs})/(g_{obs}-t_{obs})$ when the denominator is nonzero. Its error is at most $2e/|g_{obs}-t_{obs}|$. An almost vanishing denominator makes the calibration weak.

**Proof.** Write $K_{l,k,j}$ for the amplitude from the three matching copies of label $j$ into those of label $k$ in environment branch $l$. The balanced preparation gives the same reduced state for both readers, namely the uniform mixture of the four record strings. Orthogonality of the reader rows makes the amplitude for a return via $j$ equal to $K_{l,j,j}/4$. Therefore

$$
g=\sum_l\left|\frac14\sum_j K_{l,j,j}\right|^2,
\qquad t=\frac1{16}\sum_{l,j}|K_{l,j,j}|^2 .
$$

Cauchy–Schwarz gives the lower bound on $t$. Each input has total squared output at most one on the retained modes, giving the upper bound. Both bounds and every intermediate value are attainable. On the four matching record strings apply the following unitary to the first logical bit, leaving the other unchanged. Here $X$ flips that bit and $Z$ changes the sign of the component with bit value 1.

$$
\sqrt{g}\,I+i\sqrt{4t-g}\,Z+i\sqrt{1-4t}\,X .
$$

It can reproduce the whole curve of returns for every $p$ of any allowed disturbance. This simulation is specific to this score. It need not reproduce the rest of the output state. Balance matters too. On the single paired input labelled 2, cyclically shifting the recorded label can give 100% cycle return and 0% switch return.

[Exact range](../../explainer/index.html#proof/ClockNetwork.PassageFit.paired_region) · [Fits with uncertainty](../../explainer/index.html#proof/ClockNetwork.PassageFit.noisy_region) · [Deliberate copy calibration](../../explainer/index.html#proof/ClockNetwork.PassageFit.calibrated_error)

## Why repeating the test cannot settle the cause

An invisible register can store a blank with amplitude $\sqrt{1-p}$ and the label $j$ with amplitude $\sqrt p$, using mutually orthogonal modes. Sum over that register for arbitrary amplitudes $f_j$ leading to a final outcome. The result is

$$
(1-p)\left|\sum_j f_j\right|^2+p\sum_j|f_j|^2.
$$

This is exactly the probability assigned by partial dephasing. Repeat at any fixed number of contacts with a fresh hidden register each time. The identity holds recursively for **every** final mode and every complex function of the label history. Even later choices based on earlier answers can be included by retaining those answers and expanding each final branch into its paths. Lean proves the identities and decision bound for these path functions. Expanding a finite circuit into the functions is a written modeling step. Access to the hidden registers, correlated noise or a different law across contacts changes the problem.

There are two very different guessing games with equal prior odds.

* **Ideal coherence or dephasing of strength $p$?** With $n$ contacts the optimal success is $1-(1-3p/4)^n/2$. For full loss it rises from 87.5% at one contact to 99.21875% at three. The bound follows from $|\sum_j f_j|^2\le4\sum_j |f_j|^2$ at each contact, then summing accepting outcomes. Repeating the ideal reversal and requiring every return attains it.
* **Permanent loss or an inaccessible copy giving exactly that loss?** Success stays at 50% for any number of contacts. A copy made only when the apparatus selects the cycle also imitates a cycle-specific rule if that setting is available. A successful fit measures a loss of interference. It cannot identify the cause.

[Indistinguishable mechanisms](../../explainer/index.html#proof/ClockNetwork.Passage.indistinguishable) · [Best test of coherence](../../explainer/index.html#proof/ClockNetwork.Passage.decision) · [Attainment](../../explainer/index.html#proof/ClockNetwork.Passage.reaches)

## What the measurement supplies, and what it costs

For an input with amplitudes $x_i$ encode $\sum_i x_i|i,i\rangle$. Write the two bits of $i$ as $a,b$. A reader row for the pair $(u,v)$ has components $\omega^{ua+vb}/2$, where $\omega=\sqrt{-1}$. We order the columns as 00, 01, 10, 11. Read the rows in the following order for the coherent comparison above.

* Cycle (C4) uses $(0,0),(1,2),(2,0),(3,2)$.
* Switches (Klein four group) use $(0,0),(0,2),(2,0),(2,2)$.

Both matrices are unitary. Conditioned on a label, the probe amplitudes acquire the corresponding phases. Every outcome has probability $1/4$. Ignoring the outcome removes the same off-diagonal entries for either setting. Addition of the exponent pairs modulo four describes composition. One cycle operation generates all four. Each switch operation squares to identity. The group law concerns what happens **if** these operations are applied, with no assumption that the labels actually arrive in that order.

There is a quantitative distinction even if the proposed step is noisy. Test all four switch rows as inputs. The switch operations permute these orthogonal states by bitwise exclusive-or. Any single memoryless contractive step fitting three distinct switch operations on consecutive equally spaced dates must have worst error at least $1/4$ in trace distance. For target labels $a,b,c$, the input $a\oplus b$ at date zero and input 0 at date one both target $b$. They are within twice the error. One more step cannot increase their distance, yet their targets are now $a,c$ at distance one. Two more errors give the bound. Lean proves the metric argument conditional on separation and contractivity. Hidden memory or irregular dates evade it.

**Can we stay in the original energy sector while making the pattern visible?** Entangle the input equally with an untouched reference. Let $s$ be the probability the final clock still matches the probe. On separate trials let $F$ be the average probability of passing the reported ideal phase test on probe and reference. Count all reports. The reader acts only on the clock and its apparatus. For $d$ matched labels the sharp bound is

$$
dF\le (\sqrt{s}+\sqrt{(d-1)(1-s)})^2.
$$

For four labels, exact retention gives only $F=1/4$. Perfect phase evidence gives only $s=1/4$. The largest possible common score is **75%**. This concerns the state at readout. A successful later undo can restore the input while removing the evidence.

For the proof, split each output amplitude into the matching term and the other $d-1$ terms. Cauchy–Schwarz bounds the latter. The triangle inequality over all output branches yields the displayed inequality. Attain it with amplitudes proportional to the target phases, weighted by $\sqrt{s}$ on matches and $\sqrt{(1-s)/(d-1)}$ elsewhere. Column orthogonality gives a physical isometry for either reader. This assumes clock-local access. Stationarity of the starting state does not make the reading apparatus autonomous or energy conserving.

[Metric obstruction](../../explainer/index.html#proof/ClockNetwork.Passage.grid_spacing) · [Readout tradeoff](../../explainer/index.html#proof/ClockNetwork.PassageSector.frontier) · [Attainment for both readers](../../explainer/index.html#proof/ClockNetwork.Passage.simultaneous)

## What could be original here?

**Established ideas.** [Page and Wootters](https://doi.org/10.1103/PhysRevD.27.2885) motivate evolution relative to a quantum clock. [Piani](https://arxiv.org/abs/1411.0397) studies how measurements on one output can realize different decompositions of a channel. [Buscemi, Chiribella and D’Ariano](https://arxiv.org/abs/quant-ph/0611070) discuss erasing decoherence. Equality of the two returns under common local noise also follows from [Schumacher’s entanglement fidelity](https://arxiv.org/abs/quant-ph/9604023). The flag test specializes [Chefles, Jozsa and Winter, Lemma 1(b)](https://arxiv.org/pdf/quant-ph/0307227) on transformations of two pure inputs. The sector inequality has the geometry of a [Landau–Pollak uncertainty bound](https://arxiv.org/abs/1308.4029).

[Chiribella, D’Ariano and Perinotti](https://arxiv.org/abs/0904.4483) provide a framework for networks with memory. The optimal repeated score can also be deduced from standard discrimination theory for [jointly teleportation-covariant channels](https://arxiv.org/pdf/1803.02834). Indeed partial dephasing randomly applies one of four diagonal phase powers with identity weight $1-3p/4$. Even seeing the random list would leave the all-identity ambiguity. Equal superpositions distinguish those four powers. Our path proof gives a direct finite calculation.

**Candidates for closer comparison.** The useful combination is a fixed paired clock, two measurement laws, a sharp fit of the whole return curve by one unitary, explicit bounds with calibration error and a control that changes the feasibility of selective dephasing while preserving both conditional laws. The exact clock-local readout frontier and its attaining instruments are another candidate. The individual ingredients have strong precedents. This comparison establishes no priority and resolves no identified open conjecture.

**The most useful next test** would randomly interleave both settings, a bypass, a retained copy, the sign change and the full undo. Verify the records on separate trials. Independently bound how much setting information the intervening process can receive. A violation would challenge the specified model, including its isolation assumptions. To argue that succession emerges, a further prediction must distinguish a history generated from inside from a stationary description of all the records. [Compare the static explanation](CLOCK_PRIORITY.md) and [the intervention tests](REVIEW.md).

## Reproduce the argument

The Lean files cover finite amplitudes and inequalities. They assume the stated access, normalization and process model. No laboratory isolation or physical passage of time is certified.

* [Direct stationary measurement and the limits of one-sided access](../../explainer/index.html#source/studies/formal/ClockPassageStatic.lean)
* [Two reader tables and the grid obstruction](../../explainer/index.html#source/studies/formal/ClockPassageBasis.lean)
* [Encoding, two copies, reversal and paired return](../../explainer/index.html#source/studies/formal/ClockPassageJoint.lean)
* [Full return and hidden states](../../explainer/index.html#source/studies/formal/ClockPassageReturn.lean)
* [Exact region of possible returns](../../explainer/index.html#source/studies/formal/ClockPassageFit.lean)
* [Inference, calibration and simultaneous error bounds](../../explainer/index.html#source/studies/formal/ClockPassageInference.lean)
* [Common projection, flag cost and phase control](../../explainer/index.html#source/studies/formal/ClockPassageFlag.lean)
* [Path histories and decision probabilities](../../explainer/index.html#source/studies/formal/ClockPassagePaths.lean)
* [Energy retention and the phase test](../../explainer/index.html#source/studies/formal/ClockPassageSector.lean)
* [Numerical examples and expected output](../../explainer/index.html#check/time/check_clock_passage)

Run `python3 -Werror studies/formal/check_clock_passage.py` with NumPy from the repository root. The examples compare direct matrix calculations, including a 64-dimensional apparatus, against the formulas. The percentages above are model predictions.
