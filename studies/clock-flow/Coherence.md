# A coherent command separates two accounts of the same records

[Study 26](README.md) · [Classical commands](Twins.md) · [The two clocks](Shifts.md) · [Phase reference](Bypass.md) · [Proof inventory](lean.tsv)

In the balanced clock example, either setting by itself produces exactly the same system and record state under both accounts. A resident who can keep the two commands in a superposition and inspect the entire output can separate them. A single yes/no test accepts with probability **one** in the proposed experiment and **one half** in the one-question account on the equal mixture. The test conserves the total charge. **The very state it detects also satisfies the zero-charge constraint.** So the resident has learned something about the kind of correlation present. The origin of that correlation remains open.

## What the extra resource buys

Let $P$ be a sharp question, $P_1=P$, $P_0=I-P$, $U_1=U$, $U_0=I$, and $R$ the source state. The controlled experiment specifies an isometry $V$ by its blocks
$$
 V_{sab}=2^{-1/2}P_b U_s P_a,\qquad X=V R V^\dagger .
$$
The command $s$ and the answers $a,b$ are neutral registers. The full matrix $X$ retains the terms between different $s$. Knowing both experiments with definite $s$ leaves those terms undetermined. The relative phase, the physical control of $U$, and access to a joint measurement are extra assumptions.

Let $\widehat P$ be $P$ on the remaining system alone. The alternative class consists of **all** density matrices $Y$ satisfying $[\widehat P,Y]=0$. They can contain arbitrary correlations and interference within either answer sector. This is a restriction on the output, independent of any interpretation of the labels. For example, the [one-question decoder](Twins.md) can coherently assign $a=b\mathbin{\mathrm{xor}}s$. Its operators commute with $P$, so its output belongs to this class whenever $[P,R]=0$.

## A single test against the whole class

Set $E=VV^\dagger$, $J=2\widehat P-I$, and use the effect
$$
 T=\tfrac12(E+I-JEJ).
$$
It is the average of two projections. Since $JTJ=I-T$, every alternative above has $\operatorname{tr}(YT)=1/2$. Write $Q=U^\dagger P U$ and $D=(P-Q)^2$. From the [repeated question](Repeat.md), $0\le D\le I$ and $m=\operatorname{tr}(RD)$ is the probability of different answers in the definite $s=1$ arm. Then
$$
 V^\dagger J V=(2P-I)(I-D),\qquad
 \operatorname{tr}(XT)=1-\tfrac12\operatorname{tr}(R(I-D)^2)
                    \ \ge\ \tfrac12+\tfrac m2 .
$$
The compression follows by summing over the last answer. For $s=1$ the retained question pulls back to $PQP+(I-P)Q(I-P)$. For $s=0$ it pulls back to $P$. The two terms have equal weight. Squaring the compressed reflection removes $2P-I$ because $D$ commutes with $P$.

There is an exact boundary, even for singular or initially coherent sources.
$$
 [\widehat P,X]=0\quad\Longleftrightarrow\quad [P,R]=0\ \text{ and }\ m=0 .
$$
The test forces $m=0$ in the forward direction. A compression onto the idle arm recovers $R/2$, giving $[P,R]=0$. Conversely zero discrepancy gives $UPR=PUR$. This passes the question through every occupied block of $V$, proving commutation for the full state. When $[P,R]\ne0$, a signal can reflect coherence already present in the source.

## How much can any measurement gain?

For a state $X$, define $Z=(X+JXJ)/2$. It belongs to the alternative class. It preserves all charges commuting with $J$ and $X$, including exact zero support when applicable. For **each** effect $F$, the valid effect $T_F=(F+I-JFJ)/2$ satisfies
$$
 \operatorname{tr}((X-Y)T_F)=\operatorname{tr}((X-Z)F)
 \quad\text{for every alternative } Y .
$$
It preserves every charge shared by $J$ and $F$. Thus $Z$ is a closest alternative for the largest probability gap, and a test for $Z$ can be made uniform against the whole class. The same argument works with conserving effects.

For $[P,R]=0$, the largest uniform gap $g$ obeys
$$
 \frac m2\ \le\ g\ \le\ \frac{\sqrt{m(2-m)}}2.
$$
For the upper bound factor $X$ and $JXJ$ using $V\sqrt R V^\dagger$ and $JV(2P-I)\sqrt R V^\dagger$. Their real Hilbert–Schmidt inner product is $1-m$. The [two-factor inequality](formal/RecallContrast.lean) bounds every effect on these two densities. Averaging them to form $Z$ halves the gap. At $m=1$ the two bounds coincide. A probability gap of $1/2$ allows error in a single trial.

## Both bounds are sharp at every rate

Fix $0<m\le1$. For the upper end use a maximally mixed qubit, $P=|0\rangle\langle0|$ and the real reflection
$$
 U=\begin{pmatrix}\sqrt{1-m}&\sqrt m\\\sqrt m&-\sqrt{1-m}\end{pmatrix}.
$$
Here $D=mI$. More generally, for any experiment with this scalar mismatch effect put $F=JEJ$ and $t=\sqrt{m(2-m)}$. Compression gives $EFE=(1-m)^2E$ and $FEF=(1-m)^2F$. Expanding the cube shows that $C=(E-F)/t$ satisfies $C^3=C$. As $C$ is Hermitian, $(I+C)/2$ is an effect. Its probability on $X$ is $(1+t)/2$, and it is fair on every alternative. All charges shared by $E,J$ are respected.

For the lower end, mix the two-clock input of certain disagreement with a cell fixed by the question and unchanged as a density by the shift. Use weights $m,1-m$. The second component is already in the alternative class. Erasing the first component costs at most $1/2$ in any probability. The mixture therefore costs at most $m/2$, exactly the guaranteed gap of the range test. The spectator occupies a different energy sector in this example. This construction requires stationarity and allows a mixture of energies. At $m=0$ the bounds agree at zero.

The examples have a source left unchanged by the shift and by the unread question. The mismatch rate alone does not specify how much coherence is accessible in the output.

## What remains possible

In the [balanced example](formal/CoherenceClocks.lean), take the equal mixture, the symmetric question and the first clock's half-period shift. The inserted and idle experiments agree separately with the corresponding one-reading decoder. The controlled output fails the commutation test maximally. Its matrix $X$ is itself a possible stationary state of the system, command and notebook under the inherited charge. Any single joint reading has exactly the same probability on that static matrix. Excluding *all* static accounts would require some further condition that forbids this matrix or its use. If the resident can independently vary the command, a proposed explanation must cover the whole family of settings. That independence needs separate justification.

## Verification

* [Test](formal/CoherenceEffect.lean), [range](formal/CoherenceRange.lean), [command](formal/CoherenceControl.lean), [isometries](formal/CoherenceSetup.lean), [retained question](formal/CoherenceQuestion.lean), [compression](formal/CoherenceCompression.lean) and [probabilities](formal/CoherenceWitness.lean).
* [Charge and support](formal/CoherenceStationary.lean), [zero discrepancy](formal/CoherenceZero.lean), [idle recovery](formal/CoherenceExtract.lean) and [exact criterion](formal/CoherenceBoundary.lean).
* [Erasure](formal/CoherencePinch.lean), [uniform comparison](formal/CoherenceNearest.lean), [factor identities](formal/CoherenceLift.lean), [upper bound](formal/CoherenceCeiling.lean) and [two clocks](formal/CoherenceClocks.lean).
* [Cubic identity](formal/CoherenceCubic.lean), [angle between ranges](formal/CoherenceAngle.lean), [optimal effect](formal/CoherenceScale.lean), [qubit](formal/CoherenceBit.lean), [upper boundary](formal/CoherenceHigh.lean), [mixtures](formal/CoherenceBlend.lean) and [lower boundary](formal/CoherenceLow.lean).
* [Numerical check](checks/coherent_command.py) directly constructs the full complex matrices, compares their eigenvalues and tests both boundaries at 51 mismatch values.
