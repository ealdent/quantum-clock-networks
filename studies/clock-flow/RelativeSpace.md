# A stationary sector can host an entire laboratory

[Study 26](README.md) · [Relative preparation](RelativeStart.md) · [Instrument criterion](StationaryMeter.md)

A reference need not move. Give each energy a compensating register label. **All finite quantum instruments on the original data have representatives inside a single eigenspace of the combined charge.** Each marginal is stationary. Joint operations can recover the full quantum information. This includes instruments that would be impossible on the original system with independent stationary apparatus.

There is a price. The new operations act on the system **and** the reference. The construction grants access to arbitrary conserving couplings between them. Conservation alone does not give a resident the means to make those couplings. Multiplication describes how proposed operations would compose if used in a specified order.

## One charge, one sector

Use a data basis $i$ with energies $e_i$ and a register basis $l$ with levels $-f_l$. Take one label $c(i)$ per distinct energy, so $e_i=f_{c(i)}$ and the $f_l$ are distinct. Define

$$
 T|i\rangle=|c(i),i\rangle,\qquad Q|l,i\rangle=(e_i-f_l)|l,i\rangle.
$$

The zero eigenspace is exactly the range of $T$, with projector $P=TT^\dagger$. Shifting the zero of the charges only relabels this sector. No interval, time translation or succession appears in its definition.

For a data state $M$ the joint state is $TMT^\dagger$. The system alone has entries $M_{ij}$ at equal energies and zero elsewhere. The register alone has the populations summed over each energy. Joint measurements retain the missing entries since $T^\dagger(TMT^\dagger)T=M$. In fact every density in the sector occurs this way. Every observable restricted to the sector has an ordinary data matrix $T^\dagger E T$ giving the same expectation.

## The operation correspondence works both ways

The following argument works for **any** isometry $T$ satisfying $QT=0$, even when there are more zero modes.

* A data unitary $U$ has the unitary representative $TUT^\dagger+I-P$. This commutes with every Hermitian charge annihilating $T$.
* For any finite complete Kraus list $K_l$ take $TK_lT^\dagger$ and one extra matrix $I-P$ to make a complete joint list on the whole space. The extra result has zero weight on the sector. Every matrix conserves charge separately. The [apparatus theorem](StationaryMeter.md) supplies a conserving realization for any grouping of the outcomes. All branch probabilities and output matrices on the sector agree.
* Conversely take any complete joint list $V_l$. Use the uniform mixture $P/n$, where $n$ is the data dimension. Ignore the outcome. Zero probability of finding the output outside $P$ suffices to certify **every** branch on **every** encoded input. The reason is the sum of nonnegative terms

$$
 \sum_l \operatorname{tr}[(I-P)V_l P V_l^\dagger]
 =\sum_l\|(I-P)V_lT\|_F^2.
$$

Consequently $V_lT=TK_l$ with $K_l=T^\dagger V_lT$, and $\sum_l K_l^\dagger K_l=I$. The restriction respects multiplication on these branches. One can condition on an outcome, group branches or compose any proposed finite sequence. This exact certificate presumes exact zero leakage. The equality also bounds the sum of squared errors for small leakage.

The extension is not unique outside the sector. Nor does the representation supply an instruction to apply a map. The same stationary space represents the identity, an exchange and every other channel in the class.

## How much reference is necessary?

Two answers describe different physical requirements. Let $n$ be the number of data basis states, $m$ the number of distinct energies and $d$ the largest energy degeneracy.

| What must survive? | Smallest possible reference dimension |
| --- | --- |
| Every data label can occur in the encoded space | $m$ |
| Only the ability to store an arbitrary $n$-dimensional state, with unrestricted choice of the reference spectrum | $\lceil n/d\rceil$ |

For the first line, a nonzero amplitude with data label $i$ needs a compensating reference energy. The explicit pairing attains the minimum. At that size the reference spectrum is nondegenerate and the sector has dimension exactly $n$. Every isometry satisfying the requirement is the pairing times a unique data unitary.

For the second, the available dimension is the sum over register levels of the multiplicities of their matching data energies. This is necessary by matrix rank and sufficient by putting the input basis into distinct available cells. It is maximized by using the largest degeneracy for every register label. For energies $(0,0,0,1,2,3)$ a two-dimensional reference suffices for abstract storage. Four levels are needed to retain all data labels. In the two-level realization all six basis states are stored in cells of data energy zero.

## Which part of the identification is fixed?

Require that **every** data observable $A$ commuting with the original energy retain its original meaning, $T^\dagger(I\otimes A)T=A$. Testing all matrix units inside each equal-energy block is equivalent, by linearity, to testing Hermitian observables there. This condition already implies coverage of every data label. At minimum reference dimension the complete freedom is

$$
 T|i\rangle = u_{e_i}|c(i),i\rangle,\qquad |u_{e_i}|=1.
$$

To see this, the residual data unitary must commute with every such matrix unit. Commuting with their diagonal entries makes it diagonal. Commuting with the rest makes its phases constant on each energy block. Every such choice works. Therefore the meaning of a cross-energy operation still needs a relative phase convention or a physical calibration. The [two-level case](RelativeStart.md) shows its effect explicitly.

## Context and proof

The use of invariant encodings has precedents including [Bartlett, Rudolph and Spekkens](https://arxiv.org/abs/quant-ph/0302111). [Loveridge, Busch and Miyadera](https://arxiv.org/abs/1604.02836) analyze the relation between relative and ordinary observables. [Höhn, Smith and Lock](https://arxiv.org/abs/1912.00033) give an equivalence of relational formulations of dynamics. The specific exercise here concerns fixed finite sectors, the cost of retaining labels, and which operations are represented. It supplies no clock trajectory.

| Lean files | Result |
| --- | --- |
| [Code](formal/RelativeCode.lean), [unitary](formal/RelativeFreedom.lean), [instruments](formal/RelativeKraus.lean), [leakage](formal/RelativeLeak.lean), [restriction](formal/RelativePull.lean) | Exact realization and converse |
| [Pairing](formal/RelativePair.lean), [marginals](formal/RelativeHide.lean), [coverage](formal/RelativeCover.lean), [minimum](formal/RelativeMinimal.lean) | Charge, local information, minimum with labels |
| [Dimension](formal/RelativeSpace.lean), [degeneracy](formal/RelativeDegeneracy.lean) | Exact cell count and unconstrained storage bound |
| [Local data](formal/RelativeLocal.lean), [commutant](formal/RelativeGauge.lean), [phases](formal/RelativeExact.lean) | Full classification at minimum dimension with calibrated data observables |

[Independent check](checks/relative_sector.py) compares instruments, mixed-state leakage, label recovery and exhaustive small dimension choices.
