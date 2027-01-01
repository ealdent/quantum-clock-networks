# A reference can supply a relative blank

[Study 26](README.md) · [The absolute blank bound](GroundStart.md) · [Stationary encodings](RelativeSpace.md)

An independent stationary apparatus cannot prepare an absolute blank with probability above one half under the [projector conservation law](GroundStart.md). **A two-level reference and a joint conserving coupling can prepare a relative blank with certainty.** Its matching output is perfectly distinguishable by a joint conserving test. The two states still give identical answers to every question about either subsystem alone.

What chooses the coupling? Even an arbitrarily long finite sequence of operations drawn from a finite list selected by the starting symmetries cannot prepare a specified relative blank with probability above half. This last statement concerns choosing a particular representative. A preparation and readout rotated together give the same predictions.

## The construction

Write $G=(X+Y)(X+Y)^\dagger/2$ as in [the channel reconstruction](GroundMap.md). Attach a two-level register and define

$$
 H=I\otimes G-|1\rangle\langle 1|\otimes I,
 \qquad T=|0\rangle\otimes(I-G)+|1\rangle\otimes G.
$$

Equivalently $-H$ is the sum of the penalty $I-G$ and the register charge $-|0\rangle\langle0|$. The essential property is $HT=0$. The matrix $T$ is an isometry. On every ground input $W$, $TWT^\dagger=|1\rangle\langle1|\otimes W$. The reference starts in a single level and is independent of the data.

For any density $M$ define the two alternatives

$$
 A=TXMX^\dagger T^\dagger,\qquad C=TYMY^\dagger T^\dagger .
$$

The test $E=TXX^\dagger T^\dagger$ is a projection. It commutes with $H$, accepts $A$ with certainty and rejects $C$ with certainty. Yet any effect commuting with **either** term of $H$ separately gives exactly the same expectation on $A,C$. Each term acts as $G$ on the encoded space. This proves the claim for local measurements and for a wider class of joint ones. The test requires access to correlations across the two factors. All preparations and readouts used here are finite.

## A deterministic preparation

On the orthogonal images of $X,Y$ define a unitary $U$ by

$$
 UX=(X+Y)/\sqrt2,\qquad UY=(X-Y)/\sqrt2
$$

and let it fix the complement. It is its own inverse. Extend any unitary $L$ as $T L T^\dagger+I-TT^\dagger$. This preserves $H$ on the whole space.

* The extension of $U$ takes the product of the definite reference level and the ground state $(X+Y)M(X+Y)^\dagger/2$ to $A$.
* The extension of $2G-I$ exchanges $A$ and $C$. The same exchange on the encoded space can be effected by changing only the relative sign of the reference levels.
* Simply selecting the joint blank projection on the initial product would also give $A$, with probability one half.

The choice of extension is a counterfactual operation. Neither its execution nor the order of these tests follows from $H$. This construction changes what counts as a blank. The reduced original system still obeys the absolute bound.

## The phase left unspecified

For any complex $z$ of modulus one, replace $T$ by $T_z=|0\rangle\otimes(I-G)+z|1\rangle\otimes G$. The charge, product input and entire original system description stay the same. Each setting has its own valid preparation, exchange and test. If the preparation uses $z$ and the readout uses $w$, then

$$
 \Pr(\text{blank})=\frac{1+\operatorname{Re}(\bar w z)}2 .
$$

This follows from the overlap $X^\dagger T_w^\dagger T_z X=(1+\bar w z)I/2$. Agreement of settings makes the probability one. Changing just one sign makes it zero. No duration is encoded in a phase difference without further assumptions.

Suppose a finite list of proposed operations respects all reference rephasings. For each rephasing $R$ and each operation $A_s$, some member $A_t$ must obey

$$
 R A_s(W)R^\dagger=A_t(RWR^\dagger)
$$

for every input. The labels may permute. From an invariant input each output then has a finite orbit. A nonzero off-diagonal reference block has an infinite orbit, so every output is invariant separately. This repeats on every branch, including normalized conditional updates whenever these are defined by such a rule. An invariant final state gives equal probabilities to the two orthogonal relative sides. The same finite-orbit proof applies to a proposed list of effects.

This rules out selecting an oriented preparation from those data by a finite covariant list. It leaves open selecting a whole equivalence class of matched experiments. An uncountable set of allowed couplings, a new interaction with a specified phase, or existing correlations can go beyond the hypothesis. One must still explain what makes an experiment happen.

## Evidence

* [Marking the charge](formal/RelativeBit.lean), [local blindness](formal/RelativeShare.lean), [perfect readout](formal/RelativeRead.lean), [the mixer](formal/RelativeMixer.lean), [deterministic start](formal/RelativeStart.lean).
* [Finite phase orbits](formal/RelativeChoice.lean), [arbitrary finite words](formal/RelativeAssembly.lean), [rotated embeddings](formal/RelativePhase.lean), [relative probability](formal/RelativeVisibility.lean), [common start and operations](formal/RelativeSettings.lean).
* [Numerical check](checks/relative_start.py) compares both reduced states and 180 choices of phase for matched and mismatched experiments.
