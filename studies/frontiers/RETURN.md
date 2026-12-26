# Can two observers tell whether a reading left a trace?

**They can measure the effect of a trace. Its cause remains ambiguous.** Lina and Max independently choose how to read their clocks, undo both readings and try again. Their second answers can tell them how often something disturbed the first reading at each site. A hidden copy, a random phase change and a rule that removes interference can all give the same result. One stationary preparation passes every version of the test.

## Try to undo a measurement

Use the [two clocks and two meters](PAIRING.md). Lina holds a clock and a meter. Max holds the other two. On separate trials, each person privately chooses to turn their own clock by a quarter cycle or leave it alone.

1. Compare the local clock and meter and write a bit into a blank memory. Keep every trial. Nobody checks the first bit outside the apparatus.
2. Give the apparatus the option of making a second copy at either site. Run the exact inverse of the first comparison **and** turn. Leave any extra copies alone.
3. Both observers compare again, this time with no turn and fresh memory. Count how often their new bits agree, sorted by the two original choices.

If anyone reads the first answers and remembers them, those memories are extra copies. Undoing only the apparatus then leaves part of the operation in place. The test uses an ordered circuit and a specified blank memory. It assumes that much structure from the start.

| First turn | All undone | Copy at Lina | Copy at Max | Both keep copies |
|---|---|---|---|---|
| Neither | 75% | 75% | 75% | 75% |
| Lina | 75% | 50% | 75% | 50% |
| Max | 75% | 75% | 50% | 50% |
| Both | 75% | 50% | 50% | 50% |

For example, change just Lina's first choice. In the second column of predictions the matching rate falls by 25 points. The first apparatus was supposed to have been reset. Its prior setting still matters.

## What exactly gets copied?

Each comparison is a [reversible local gate](PAIRING.md). When the two local qubits have one excitation between them, the answer distinguishes two relative phases. Otherwise it is a fair fallback bit. These two kinds of answers can be copied separately without changing energy. The controlled flip of a blank degenerate memory records the answer in selected sectors and writes zero elsewhere. Copying both sectors means copying the ordinary answer. Copying just the fallback has **no effect on the later agreement**, even though an actual record has been made.

At each site let $a$ be the initial switch and $c$ the fresh one. Let $m$ say whether the copy includes the one-excitation sector. Denote by $E_{c,r}$ the effect for fresh answer $r$ on the original sensor and meter, including the turn. After tracing the extra copy and ignoring the old pointer, the [effective response](../../explainer/index.html#proof/ClockNetwork.Intervene.PairTest.response_rule) is

$$
E'_{a,c,m,r} =
\begin{cases}
 I/2 & m=1 \text{ and } a\ne c,\\
 E_{c,r} & \text{otherwise}.
\end{cases}
$$

A change by a quarter turn makes the two phase comparisons perpendicular. Removing coherence in the first comparison basis erases the entire second contrast there. The two-site calculation [holds for every input density matrix](../../explainer/index.html#proof/ClockNetwork.Intervene.PairTest.echo_law), including entangled inputs and biased individual answers. If either site has the first response $I/2$, agreement is exactly one half. Otherwise it is the original rate for the fresh settings. The table uses the 75% rate of the two Bell pairs.

## Can we locate intermittent loss?

Suppose a random subset of sites retains the informative part, with the same probabilities on every setting and the same input independent of that subset. Let $w_0,w_L,w_M,w_B$ be the probabilities of neither, Lina only, Max only or both. These are probabilities that the **copy operation** is enabled, even when the answer happens to be zero. The two sites can be correlated. Write $D_J$ for agreement minus one half when the first turns are $J$ and both final turns are off.

$$
D_L=D_0(w_0+w_M),\qquad
D_M=D_0(w_0+w_L),\qquad D_B=D_0w_0.
$$

If $D_0\ne0$ there is a [unique solution](../../explainer/index.html#proof/ClockNetwork.Intervene.PairTest.recover_law).

$$
(w_0,w_L,w_M,w_B)=
\frac{(D_B,\ D_M-D_B,\ D_L-D_B,\ D_0-D_L-D_M+D_B)}{D_0}.
$$

Check that the baseline matches the input and the weights are nonnegative and sum to one. This is [necessary and sufficient](../../explainer/index.html#proof/ClockNetwork.Intervene.PairTest.readings_iff) within this model. Retention is [independent between sites exactly when](../../explainer/index.html#proof/ClockNetwork.Intervene.PairTest.separate_marks) $D_0D_B=D_LD_M$. At a [50% baseline](../../explainer/index.html#proof/ClockNetwork.Intervene.PairTest.no_contrast) the data cannot identify anything about retention. Near it the division amplifies uncertainty.

### How accurately would we need to measure agreement?

With the 75% baseline, let $q=1-w_0$. The largest and smallest true rates are $3/4$ and $3/4-q/4$. Exact reversal leaves no dependence on the first settings. Any such constant explanation misses at least one rate by $q/8$. The midpoint attains this bound. Lean [constructs an independent stationary input with that midpoint](../../explainer/index.html#proof/ClockNetwork.Intervene.PairTest.reversal_price), keeping the same gates and leaving no informative copy. Thus even with an unknown source, at $q=1$ the cutoff is **12.5 percentage points** for these four later rates. This is a worst-case distance between predictions. A statistical test needs its own uncertainty intervals. A known and fixed baseline, or additional data from the first readout on other runs, can give stronger tests.

## Two explanations survive

**A stationary source.** Use the stationary mixture in [the original comparison](PAIRING.md). It reproduces [every pair of answers](../../explainer/index.html#proof/ClockNetwork.Intervene.PairTest.echo_shadow) in the direct experiment and also every pair of final answers after reversal, for all first and fresh settings and all choices of which sectors to copy. One and the same density matrix works throughout. It correlates the preparation of the clocks with that of the meters. The direct experiment already rules out stationary sources with those preparations independent. Testing the reset answers a different question.

**A disturbance with no stored answer.** Between the read and its inverse, let $P$ project onto the outputs tagged for a copy of one. A hidden fair coin can apply $I-2P$ or do nothing, without collecting the value of the tag. For any $\rho$,

$$
\tfrac12\big(\rho+(I-2P)\rho(I-2P)\big)
  = P\rho P+(I-P)\rho(I-P).
$$

The right side is what an unread copy does. [The local channels agree on every matrix unit](../../explainer/index.html#proof/ClockNetwork.Intervene.PairTest.channel_eq), including the original pointer after the inverse. They therefore agree even with an entangled spectator and every later test limited to the accessible systems. The extra register or the coin, if made accessible, could distinguish the implementations. The inferred probabilities above equally describe this model of random loss. They cannot identify an actual surviving memory, a fundamental collapse or a first moment of time.

## What this adds and how to check it

[Scully and Drühl](https://doi.org/10.1103/PhysRevA.25.2208) proposed a quantum eraser. [Buscemi, Chiribella and D'Ariano](https://arxiv.org/abs/quant-ph/0504195) analyze when decoherence can be represented by random unitaries. Here there are only two tags and the identity above suffices in any finite dimension. The calculation specific to this device combines separate control of the two sites, a fallback-only control, reconstruction of the four probabilities and a sharp threshold against all fully reversed inputs. These are model predictions. No laboratory data or claim of priority is implied.

The [matrix check](../../explainer/index.html#check/time/check_clock_return) builds the copy and inverse gates and tests all 256 choices, both unbiased and biased states, and 165 mixtures. The [earlier cycle experiment](PASSAGE.md) addresses how a proposed permanent tick would affect interference over repeated readings.

## Proof files
* [Return after a phase flip](../../explainer/index.html#source/studies/formal/ClockInterveneKick.lean)
* [A surviving copy or random phase](../../explainer/index.html#source/studies/formal/ClockInterveneLeave.lean)
* [Second comparison at one site](../../explainer/index.html#source/studies/formal/ClockInterveneEchoLocal.lean)
* [Both observers and the stationary alternative](../../explainer/index.html#source/studies/formal/ClockInterveneEcho.lean)
* [Recover the distribution of surviving traces](../../explainer/index.html#source/studies/formal/ClockInterveneMasks.lean)
* [Independent losses and the precise tolerance](../../explainer/index.html#source/studies/formal/ClockInterveneRetention.lean)
