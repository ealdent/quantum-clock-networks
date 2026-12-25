# A goal-sensitive response with no schedule

**A stationary system can favor the action that meets an internal goal, compensate for reversed wiring, and expose that reversal to a separate check. Every state in its lowest-energy sector still has exactly the same success odds.** The command is a physical variable that the energy operator mixes. There is no independent knob that a resident observer can turn to override those odds inside the sector.

This example asks more than whether a static string contains a correct answer. It identifies the actual controlled interaction from the full stationary sector, under a restriction on contacts. It asks less than whether an observer had an experience or caused a transition. The contact pattern, the meaning of the two cues, the goal test and a low-energy condition are inputs. All results are for finite models.

## 1. Physical system

Use seven two-level systems. A dial distinguishes two regions $L,R$. A stimulus $B$ couples to a target $S$ at $L$. A goal $D$ couples to that target at $R$. Both are internal, freely variable signs. Three physical slots carry a switch and two old memory bits. The bit convention is $0\mapsto+1$, $1\mapsto-1$. Write $Z$ for reading a sign and $X$ for exchanging signs.

An action is one of two transformations of an arbitrary target, identity or flip. The sign $f\in\{+1,-1\}$ is the actuator polarity. It can be fixed or an additional inaccessible binary register making a direct sum of two laws. The command sign is $a$. Let $w=(a,m,n)$ in sign notation. Define $F$ to complement **all three** signs if the first is in the minority and otherwise leave them alone. Define the link

$$
W_f|w,s\rangle=|F(w),f a s\rangle .
$$

$F$ is its own inverse, and the majority of $F(w)$ is $a$. Thus the link is reversible on **all** old words and all target states, including coherent superpositions and entanglement with a reference. It encodes one command collectively, using the information in the switch slot itself. The old data can be recovered from $F(w)$ even if one does not know the polarity. The device does not manufacture three perfect copies. See [the encoding bound](Capacity.md).

Order the two summands as $L,R$ solely to print the Hermitian matrix

$$
H_f=
\begin{pmatrix}
 -17 Z_B Z_S -5 X_1 & -6 W_f^\dagger \\
 -6 W_f & -17 Z_D Z_S
\end{pmatrix}. \tag{1}
$$

Here $X_1$ acts on the first slot. There is no $B$ or $D$ contact in $W_f$, and no interaction giving the switch the answer $fBD$. Interchanging the summands replaces the link by its inverse and exchanges the diagonal blocks. The regions **are physically different**. The switch-mixing field is in just one region and the control is concentrated on one side of the link. This is a designed asymmetry in hardware. It installs no first reading, traversal rule, flow, pulse, blank memory or ordering of interventions. The largest term touches the dial, the three slots and $S$ together at fixed polarity. The [pairwise model](../mediator/README.md) passes a different test.

The command observable is $Z_1$ at $L$ and majority at $R$. It intertwines the link, but its commutator with (1) is nonzero by $X_1$. The stimulus and goal are conserved. A law without the mixing field would leave a fixed command sector, losing this test.

## 2. Complete solution

Use $b,d$ for stimulus and goal signs. Resolve each link in the basis at $L$, including its associated $R$ image. Put $x=bs$ and $y=d f a s$. Thus $y$ is whether the target meets its goal at $R$. For fixed $b,d,m,n,x$, the two commands correspond to $y=+1,-1$. Write the two $L$ amplitudes as $u,v$ and the corresponding $R$ amplitudes as $w,z$. This groups the entire space into four-dimensional invariant blocks. The quadratic form of $H_f+25I$ is

$$
(8+j)(|u|^2+|v|^2)+8|w|^2+42|z|^2
-10\operatorname{Re}(\bar u v)-12\operatorname{Re}(\bar u w+\bar v z),
\qquad j=17(1-x).
$$

For $x=+1$ it is exactly

$$
\frac{|15u-20w|^2}{50}+
\frac{3|2v-14z|^2}{14}+\frac{|14u-20v|^2}{56}.
$$

For $x=-1$ it is

$$
5|u-v|^2+|6u-w|^2+|6v-z|^2+|u|^2+|v|^2+
7(|w|^2+|z|^2)+34|z|^2.
$$

Consequently the minimum energy is $-25$. Each choice of $b,d,m,n$ gives exactly one ground ray, with $x=+1$ and normalized amplitudes

$$
(u,v,w,z)=(20,14,15,2)/\sqrt{825}.
$$

All their linear combinations are allowed. The ground space has dimension 16 at fixed polarity. The old two-bit memory can carry arbitrary quantum data. The stimulus and goal can be independent and fair, as they are under the normalized ground projector. We did not set the target equal to the stimulus in a boundary state. **The law and the ground restriction together enforce that exact correlation at $L$.** This is a real information resource. There is no universal arbitrary-input claim for the target in the ground space.

| Joint or conditional test | Exact result for every ground state |
|---|---:|
| Dial at $R$ | $229/825$ |
| Command equals $f b d$ given $L$ | $400/596$ |
| Decoded command equals $f b d$ given $R$ | $225/229$ |
| Target meets the goal given $R$ | $225/229$ |
| Target and stimulus give the physical action sign $fa$ given $R$ | $1$ |
| Majority, target and stimulus give $f$ at $R$ | $1$ |

Conditional claims also hold at fixed values of the classical cues that have nonzero weight. For the uniform ground ensemble the switch has no bias on its own. The dependence is on the **combination** of two cues. Inverting the wire reverses the favored command with unchanged success probability. This compares two sectors, with no premise that a failure happened and was learned from.

**Separate verification.** The stimulus and the target at $R$ give $b\,s_R$ without reading a slot. Their product is $fa$ whenever $x=+1$. A comparison with the three-slot majority therefore gives the hardware polarity. At any energy, the probability of the joint event “$R$ and wrong polarity estimate” is at most $\langle H_f+25I\rangle/7$ by the second sum of squares. To bound the error conditional on $R$, divide by the observed weight of $R$. This guarantee concerns the two calibrated wirings. It does not cover arbitrary corruptions of the reference. The [independent four-action test](../audit/README.md) includes an omission at fixed command.

**Two ways to overinterpret the table.** First, a 98.25% response is conditional on a particular part of the state. The unconditional joint weight of $R$ and success is $225/825$. Second, the static ground solutions are not histories of the relation $\psi_R=W_f\psi_L$. That equality is false here. The two components have different amplitude ratios. The physical interaction is an off-diagonal block of the energy operator, identifiable as shown below. No sequence of gates has been inferred. With real basis ground vectors the individual hopping currents vanish.

## 3. What can actually be chosen?

Fix the goal, stimulus and polarity. Within the sector **no transformation at all**, even with global access, changes the conditional success odds while leaving the output in the sector. The table is an operator compression identity. Reweighting the unknown old words, entangling them, selecting a subset of ground states, or altering a phase cannot change it. An operation that changes the cues or the hardware changes the question.

Even allowing departures, forcing the opposite response whenever $R$ is sampled bounds the probability of still passing the ground test by $600/825=8/11$. Forcing success bounds it by $821/825$. To prove the first, delete the $w$ component in every block and project onto the given normalized ray. Its remaining squared length is $(400+196+4)/825$. The Cauchy–Schwarz inequality (/ˈkoʊʃi ʃwɔrts/) gives the claim, and the normalized surviving component attains it. Deleting $z$ gives the second result. A successful selective test can still have failures on discarded branches.

[The retention theorem](Retention.md) answers a stronger question. Even a global observer cannot keep an exactly truthful, sector-preserving binary record of **whether the goal is met** here. The sign of the wiring can be stable, since it is a fixed or conserved parameter. A record of the individual command at $R$ is a different demand. With fixed stimulus and goal it would also reveal success, and fails the same stability test. A stationary state can encode a dependable response while failing to support a durable log of its exceptional outcomes.

### The gain is tunable and has a cost

Replace $17,5,6$ by arbitrary positive $h,g,t$, respectively. In the $x=+1$ block write the ground energy $-E$. It has a strictly positive eigenvector up to normalization. Taking absolute values cannot increase the energy and a zero component of a nonnegative ground vector would force all its neighbors to vanish. The positive vector is unique up to scale, since two independent ground vectors could be combined to have one zero. The $x=-1$ block costs an extra $2h$ on both $L$ components and thus has strictly higher minimum. The upper-left to upper-right matched pair alone gives $E\ge h+t$, with strict inequality by the same nonvanishing argument.

Define $z_0=t/(E-h)$, $\eta=(E-h)/(E+h)$ and $r=v/u$. All three are strictly between zero and one. Indeed the last two row equations give $w/u=z_0$ and $z/v=z_0\eta$. Substituting into the other two rows gives

$$
r^2=\frac{1-z_0^2}{1-\eta z_0^2},\qquad
p_L=\frac1{1+r^2},\quad
p_R=\frac1{1+\eta^2 r^2},\quad
\frac{\Pr(R)}{\Pr(L)}=\frac{z_0^2(1+\eta^2r^2)}{1+r^2},
$$

where $p_L,p_R$ are the command accuracies. Hence $p_R>p_L>1/2$ for the **entire positive family**. Also

$$
\Pr(R)(2p_R-1)<2\Pr(L)(2p_L-1).
$$

After substitution the positive difference is proportional to $1-r^2+r^2(1-\eta)^2$. A record with near-perfect conditional success can coexist with a nearly random switch at $L$ only if that record region becomes rare in this family. For example choose $E-h=1$, $E+h=1/\eta$, $t=z_0$ and $g=\sqrt{(1-z_0^2)(1-\eta z_0^2)}$, taking $\eta,z_0$ small. Equal success statistics on different parts of a dial cannot be assumed.

## 4. Can an unrelated law fake the actuator?

The answer depends sharply on what else is known. A survey of classical readings alone cannot establish any interaction. The diagonal of the stationary density matrix defines a classical joint law with the same readings. An unconstrained Hamiltonian can even share the entire subspace, for example a multiple of its complementary projector. We now **fix the two onsite blocks** in (1) and allow an arbitrary complex off-diagonal operator, including zero, on just the three slots and target. No matrix element of that operator may depend on the cues. No unitarity or known ground energy is needed.

**Identifiability theorem.** If the normalized ground projector of (1) is stationary under the candidate law, the candidate off-diagonal block is exactly $-6W_f$.

Let $V=\binom{l}{r}$ be the isometry whose columns are the 16 ground vectors. Write $P=VV^\dagger$ and let the difference of the two energy operators be $\Delta$ with lower-left block $T$, extended by identity on the cues. Stationarity means $[P,\Delta]=0$. Hence $\Delta V=V K$ with $K$ Hermitian. In particular

$$
T^\dagger r=lK,\quad Tl=rK,\qquad l^\dagger l=pI,\quad r^\dagger r=qI,
\qquad (p,q)=(596,229)/825.
$$

The matrix $r^\dagger T l$ is both $qK$ and $pK^\dagger$. Thus $K=0$ and $Tl=0$. Strip off the untouched cues. For each old word and target sign $s=b$, varying $d$ gives the two columns $(20,14)$ and $(14,20)$ on the command, up to common normalization and exchange. They span both commands. Varying the other signs spans every actuator input. Thus $T=0$. A field that left the target disconnected is excluded under these calibration assumptions.

**Robust version.** Write $T_0$ for the difference on hardware alone, use the Frobenius (/froʊˈbiːniəs/) norm $\|\cdot\|_F$ and put $Z=(I-P)\Delta V$. The two row equations now have additive residuals $Z_L,Z_R$. Comparing the two expressions for $r^\dagger T l$ gives
$|p-q|\|K\|_F\le\sqrt p\|Z_L\|_F+\sqrt q\|Z_R\|_F\le\|Z\|_F$.
The two command columns have smallest singular value $6/\sqrt{825}$. Summing their squared output norms, including all other words, yields

$$
\frac6{\sqrt{825}}\|T_0\|_F\le\|Tl\|_F\le\|\Delta V\|_F
\le\sqrt{1+(825/367)^2}\ \|Z\|_F .
$$

Here $\sqrt2\|Z\|_F=\|[H_{\rm candidate},P]\|_F$. This is a calibration inequality, not an assertion that an observer can perform complete tomography internally. If the link is allowed to depend on $b$, it can be arbitrarily modified on $s\ne b$ while keeping the ground vectors stationary, for instance by a phase change there. One stationary vector also need not probe all columns.

## 5. Which direction can be recovered?

For a known partition into physical slots, the identified block has a one-slot selector at $L$. At $R$ the inverse block requires majority. Pulling the target sign across the link gives $fZ_1 Z_S$ on one side and $f\,\mathrm{Maj}(Z_1,Z_2,Z_3)Z_S$ on the other. Every slot is essential to the latter operator. For a fixed change of one hardware bit, exactly half of the uniform words change the majority. In contrast, changing the first bit on the concentrated side always exchanges the action. The [general edit calculation](Capacity.md) allows arbitrary quantum control within the touched subset.

This identifies a direction **from concentrated to distributed control** relative to the supplied physical partition. It is visible without assigning a time coordinate. A joint relabeling of the three slots by $F$ removes the distinction if one allows arbitrary nonlocal redefinitions of the parts. The assay concerns the link on all test inputs. It does not assert free access to those inputs inside a ground state. Interpreting the simpler selector as earlier would require an additional physical principle.

## Proof coverage

[Response.lean](Response.lean) verifies the exact block decomposition into squares, kernels, weights, forced-outcome bounds, coding, decoding and polarity tests. [Identify.lean](Identify.lean) verifies the rectangular matrix obstruction for all dimensions over real coordinates, usable on complex spaces by taking real and imaginary components, and the frame estimates. [Capacity.lean](Capacity.lean) checks the scalar gain bound and recording inequalities. [Retention.lean](Retention.lean) addresses the separate stability question. [check.py](check.py) constructs both physical matrices, checks the full 16-column sector and every reported compression exactly, certifies the shifted rank by a modular minor and the real kernel, and tests 361 alternative parameter pairs. The physical interpretation, general family eigenvector reduction and norm estimates are written arguments.
