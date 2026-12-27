# Can two local contacts produce a conditional interaction?

Unreviewed mathematical note · December 24, 2026

**Yes as a relation inside one stationary state. The ability to initiate it remains open.** A three-level dial can couple separately to an observer's switch and a quantum system. The stationary law then forces a specific interaction between the switch and system when comparing two dial labels. A two-level dial cannot do this with a genuinely idle setting under the assumptions below. Giving a separate memory even one perfect bit of dial information creates a second obstruction. Keeping precisely the same coherent relation then requires interactions beyond pairs of subsystems.

All three conclusions concern a specified tensor decomposition and ground subspace. The dial is a finite set of distinguishable configurations. We supply no clock rate, sequence, endpoint boundary condition or change of energy law. A graph of possible couplings, the partition into subsystems and the physical basis for comparing amplitudes are inputs. They matter.

## 1. One fixed law, no direct contact between the two systems

Let $D$ have three labels $0,1,h$. Let $O$ be a two-state control and $S$ the tracked quantum system. Write $A=Z_O$, where the Pauli matrix $Z$ has eigenvalues $+1,-1$ on $|0\rangle,|1\rangle$. For now $S$ is a two-state system too. Put $P=|1\rangle\langle1|_S$. Write $x,y,z$ for the joint $OS$ amplitudes at the three labels in that order. For any $t>0$ the energy is

$$
\frac{\|z-t A x\|^2}{1+t^2}
+\frac{\|(I-P)(y-x)\|^2}{2}
+\frac{\|P(ty-z)\|^2}{1+t^2}. \tag{1}
$$

The first summand couples only $D,O$. The other two together couple only $D,S$. These locations permit finite, possibly strong interactions between the dial and each qubit. No direct $O,S$ term appears. The coupling to $S$ compares two different pairs of dial labels on the two eigenspaces of $P$. This routing and the sign in the $D,O$ coupling are engineered ingredients.

**Solving the constraint.** Zero energy requires $z=tAx$ and $ty=t(I-P)x+Pz$. Hence the entire ground subspace is the image of the isometry

$$
W\phi=\frac{|0\rangle\phi+|1\rangle C\phi+t|h\rangle A\phi}
 {\sqrt{2+t^2}},\qquad
C=I-P+PA=\operatorname{diag}(1,1,1,-1).\tag{2}
$$

Here $\phi$ is arbitrary, including entangled states, and can carry a separate test reference. Every label's probability is independent of $\phi$. The relations hold for superpositions of the switch values. $C$ is the controlled phase flip, sometimes written CZ. With the switch at 0, the compared carrier states agree. With it at 1, the relation is $Z_S$. Thus for the carrier state $(|0\rangle+|1\rangle)/\sqrt 2$, the two compared states in the active case are orthogonal. On the product of two such equal superpositions, $C$ gives a maximally entangled state. The relation is stronger than a truth table of diagonal probabilities.

The mechanism is straightforward. The $S$ component selected by $P$ agrees with the amplitude at $h$ up to normalization. The complementary component agrees with the amplitude at 0. The switch fixes the relative sign between those two amplitudes. This explains how the sign can matter at the other contact under a stationary constraint. The third level has nonzero weight, even though a test comparing just 0 and 1 does not inspect it.

**Generality.** For any unitary $V$ on a finite system $S$, keep the first term of (1) and replace the last two by the squared norm of

$$
y-\tfrac12(I+V)x-\tfrac1{2t}(I-V)z.
$$

This still uses only $D,S$. Now the two settings give exactly $I,V$, respectively. This extension explicitly supplies $V$ in the coupling. The gap computations below concern (1).

**Reversal and a local attempt to activate the switch.** In (2), $C=C^\dagger$ and $C^2=I$. Comparing 1 to 0 yields precisely the same rule as comparing 0 to 1. Also $C$ is symmetric between the two qubits. For general $V$, reversing the comparison gives $V^\dagger$. No direction follows from the solution. The signs in (1) make $Z_O$ conserved, so the law does not itself flip the control. Calling $O$ an agent adds an interpretation to one subsystem.

A deterministic device touching only $D,O$ cannot change the definite switch from 0 to 1 inside this code for every input. In setting 0 the state is a product of the dial and switch with any carrier. In setting 1 the relative $Z_S$ appears at label 1. With the carrier initially in the equal superposition above, a trace-preserving operation confined to $D,O$ leaves its pure marginal unchanged. Every state in setting 1 of (2) has a carrier marginal of the form $(1-w)\rho+w Z\rho Z$ with $w=1/(2+t^2)$, which cannot be that pure superposition for $0<w<1$. The [earlier access result](../../intervention/graph/Access.md) addresses this kind of test more generally. A suitable transformation involving $S$ can map the two ground sectors into one another, but the availability of that transformation is another premise.

## 2. Two labels cannot implement the same task

Require the ground space to consist **exactly** of the graph of the controlled unitary comparing two dial labels, with nonzero input-independent label probabilities. The Hamiltonian is an arbitrary sum of terms on $D,O$ and $D,S$, including single-site terms. It may mix the control eigenstates away from the ground space. Subtract its lowest eigenvalue. All remaining energies are nonnegative.

For $C$ in (2) a short proof suffices. Apply the same normalized dial state $d$ representing the idle comparison to each of the four product basis vectors $|o,s\rangle$. Let the four energies be $E_{os}$. Since each term can see at most one of $o,s$, they satisfy

$$
 E_{00}+E_{11}=E_{10}+E_{01}. \tag{3}
$$

The three agreeing cases have zero energy, forcing the fourth case to have zero energy too. But $d\otimes|11\rangle$ contradicts the required relative minus sign. This argument fails for a law that already couples $O$ directly to $S$.

**The obstruction survives sector phases.** Allow arbitrary $V$ with at least two distinct eigenvalues in the active setting, including an overall phase. Absorb the idle setting's common phase into the dial basis. In the two-by-two block matrix of $H$ in that basis let $G=H_{11}$. It is positive definite since no nonzero ground vector can have vanishing label-0 amplitude. If $U$ is the desired controlled unitary and $r>0$ is the common amplitude ratio, the lower block equation gives $H_{10}=-rG U$. Let $G_0,G_1$ denote diagonal observer blocks of $G$. The allowed pair terms imply

$$
G_1-G_0=\mu I_S,\qquad G_1V-G_0=\lambda I_S.
$$

Consequently $G_1(V-I_S)=(\lambda-\mu)I_S$. If the scalar vanishes, $V=I_S$. Otherwise the eigenvalues of $V$ all lie on the same ray from 1 with strictly positive offsets in the common direction, since $G_1$ is positive definite. A ray from 1 meets the unit circle in at most one other point. So $V$ is scalar in every case. This result requires literal agreement of the carrier in the idle branch up to a scalar. A dial-dependent change of carrier coordinates can turn a non-idle branch into an apparent idle branch. It changes the task.

## 3. The energetic price of a rarely occupied third label

Write $g=\Delta/L$ where $\Delta$ is the gap to the first positive energy and $L$ the total energy span. In this section shift and scale the law to energies in $[0,1]$. Take two labels of equal weight $(1-\epsilon)/2$, $0\le\epsilon<1$, related by exactly $C$ of (2). The remaining amplitude has squared norm $\epsilon$ on every normalized input, so for $\epsilon>0$ it is $\sqrt\epsilon$ times an isometry $R$ to the remaining sector. Take the specified code as the full ground space. Use $d=(|0\rangle+|1\rangle)/\sqrt2$ for (3).

**Any remaining sector, even an entangling one.** Let $\Pi$ be the code projection. The energy operator satisfies $g(I-\Pi)\le H\le I-\Pi$. The three idle comparisons have weight $1-\epsilon$ in the code, while $d\otimes|11\rangle$ is orthogonal to it. Thus

$$
(1+\epsilon)g\le E_{00}+E_{11}=E_{10}+E_{01}\le2\epsilon. \tag{4}
$$

If the actual ground projection differs from the specified one by operator norm at most $\delta$, each energy estimate changes by at most $\delta$. The right side becomes $2\epsilon+4\delta$. A small unintended direct coupling can also be included by adding the absolute error in (3).

**One extra label with a local hidden operation.** Write $F_{os}$ for the energy of $R|os\rangle$. Require that these four expectations obey the same corner law (3). This holds for a single remaining label with a product unitary on $O,S$, as in (2), or for a diagonal unitary in the product basis. No diagonal restriction on the excited-state Hamiltonian is needed. For the three agreeing corners the null-vector condition forces

$$
(1-\epsilon)E_{os}=\epsilon F_{os}.
$$

Indeed $H^{1/2}$ acting on the two pieces of the ground vector gives opposite vectors of the same norm. Use both corner laws to extend this energy identity to 11, where the two corresponding vectors are not required to cancel. Since $F_{11}\le 1-\epsilon$ by the projection bound, the result is

$$
\boxed{g\le E_{11}\le\epsilon.} \tag{5}
$$

**Attainment.** In (1), $\epsilon=t^2/(2+t^2)$. For fixed $o,s$, the energy matrix on the dial is the sum of two unit rank-one projections. Their defining vectors are proportional to $(-t(-1)^o,0,1)$ and either $(-1,1,0)$ or $(0,t,-1)$. The absolute overlaps are $t/\sqrt{2(1+t^2)}$ and $1/(1+t^2)$, respectively. The positive eigenvalues of each sum are one plus and one minus the corresponding overlap, from the two-vector Gram matrix. For $0<t\le1$ the second overlap dominates. Therefore

$$
g=\frac{1-1/(1+t^2)}{1+1/(1+t^2)}
=\frac{t^2}{2+t^2}=\epsilon.
$$

This saturates (5) for every $0<\epsilon\le1/3$. In particular the uniform dial has ratio $1/3$. We make no sharpness claim for (4) with an arbitrary hidden isometry or for (5) above $1/3$. A small ratio indicates poor energetic separation relative to the interaction scale. It gives no physical waiting time.

## 4. Even one separate recorded bit changes the required physics

Return to the exact three amplitudes of (2), now asking that a distinct register $M$ carry a normalized pure memory state $m_i$ for each dial label. The complete ground space is required to be exactly

$$
W_M\phi=\sum_{i\in\{0,1,h\}}\sqrt{w_i}|i\rangle |m_i\rangle U_i\phi,
\quad (U_0,U_1,U_h)=(I,C,A).
\tag{6}
$$

Here the $w_i$ can be any positive probabilities. This is a coherent record. It does not assume any irreversible writing process. Every comparison still uses the same unknown $\phi$. Changing this sector changes the result.

Use **any** Hamiltonian $H$ with (6) as precisely its ground subspace and gap $\Delta>0$, with its ground energy shifted to zero. For comparison, allow any sum $G$ of at most two-subsystem interactions on $D,M,O,S$, including terms on $O,S$ or $M,S$. Let $L_G$ denote its energy span. For a chosen singleton $i$ put $w=w_i$ and

$$
\delta_i^2=\frac{1}{1-w}\sum_{j\ne i}w_j|\langle m_i|m_j\rangle|^2.
$$

**Record bound.** In operator norm,

$$
\boxed{2\Delta\sqrt{w(1-w)}\le 2\|H-G\|+L_G\delta_i.} \tag{7}
$$

A perfect binary record distinguishing $i$ from both other labels gives $\delta_i=0$. Every nonconstant deterministic coarse reading of three labels isolates at least one label. Thus no Hamiltonian built solely from pair terms can have the specified coherent ground space with even one such perfect bit. For $H=G$ with an imperfect record, (7) requires $\Delta/L_H\le\delta_i/(2\sqrt{w(1-w)})$.

**Proof.** Put $s=\sqrt w$, $r=\sqrt{1-w}$ and $a=|i,m_i\rangle$. The diagonal signs of the three $U_i$ are

| $os$ | 0 | 1 | $h$ |
|---|---:|---:|---:|
| 00 | + | + | + |
| 01 | + | + | + |
| 10 | + | + | − |
| 11 | + | − | − |

For each choice of singleton there are two logical basis vectors $p,q$ for which the relative signs of **both** remaining labels reverse. Take $(00,11)$ for 0, $(10,11)$ for 1, and $(00,10)$ for $h$. Up to overall phases the two code vectors are

$$
(sa+rb)\otimes|p\rangle,\quad(sa-rb)\otimes|q\rangle,
$$

with one common unit vector $b$ on $D,M$ supported on the remaining labels, whose coefficient magnitudes are $\sqrt{w_j}/r$.

For a logical basis vector $u$ write $H_u=\langle u|H|u\rangle$ on $D,M$. Both diagonal energies $\langle a|H_u|a\rangle$ are at least $r^2\Delta$, by their ground projections. Taking the $a$ component of the two null equations gives

$$
2sr\Delta\le \operatorname{Re}\langle a|(H_q-H_p)|b\rangle.
$$

Replacing $H$ by $G$ costs at most $2\|H-G\|$. In $G_q-G_p$ every term acting jointly on $D,M$ cancels, and every term acting trivially on $D$ has zero off-diagonal element between $a$ and $b$. Thus for this matrix element one can replace $b$ by its projection onto memory $m_i$, of norm $\delta_i$. Finally $\|G_q-G_p\|\le L_G$ since the two compressions have spectra in the same interval. This proves (7).

**Exact cost for the bit “is the label 1?”** Use orthogonal flag values $m_1=1$, $m_0=m_h=0$. The minimum possible distance to pair terms, over Hamiltonians realizing (6) with fixed gap $\Delta$, is exactly $\Delta\sqrt{w_1(1-w_1)}$. At equal weights this is $\sqrt2/3$ times the gap.

To see attainment set $\Delta=1$ and construct $G$ with the following terms.

- On matched dial and flag labels $(i,m_i)$ put diagonal energy $1-w_i$. On mismatched labels put energy 2.
- Couple 0 to $h$ by $-\sqrt{w_0 w_h}\,A$ and its adjoint, independently of the flag.

These are terms on $D,M$ and $D,O$. In the matched sector the missing blocks of $I-W_M W_M^\dagger$ are only those joining label 1 to the pair $0,h$. Add those blocks and their adjoints as a correction $K$, extended by zero on the mismatched sector. The corrected $H$ is the desired projection complement on the matched sector. All mismatched states have energy at least $2-\sqrt{w_0w_h}>1$. The block of $K$ from label 1 to the other two is a scaled isometry with squared scale $w_1(w_0+w_h)$, so $\|K\|=\sqrt{w_1(1-w_1)}$. Scaling yields equality in (7). This construction permits unrestricted higher-body corrections. It does not assert that one particular three-body term attains the minimum.

**What if only three-body terms are allowed?** For (2) a simple exact realization exists. Add a positive penalty for flag value 1 to the original Hamiltonian with a free flag. Conjugate the sum by the unitary that toggles the flag only at dial label 1. The two pair couplings become at most three-body terms and the penalty becomes a pair term. This is a specification of a new static Hamiltonian. It supplies no physical scheduling of a flag operation.

**A different measurement test.** Tracing out a binary flag that perfectly distinguishes the singleton from the other two labels after embedding (2) in (6) deletes coherence across the cut. The resulting state on $D,O,S$ fails membership in the original ground subspace with probability $2w(1-w)$ on every logical input, since the two code components compress to $w I$ and $(1-w)I$ when the labels on the larger side share one flag. For a perfect binary flag and equal weights this is $4/9$. Further distinctions within the larger side can change the number. This is a projection test on the original system, distinct from the Hamiltonian distance in (7).

## 5. How many bodies must couple to retain many records?

Suppose the same dial bit is copied into $m\ge 1$ physically separate memory subsystems. Each one can distinguish a fixed singleton $i$ from both other labels with certainty. In (6) the conditional state $m_i$ now lives on their tensor product. It may be entangled across the memories. Keep the full coherent ground-space requirement, the same $D,O,S$, and no additional uncounted subsystems.

**Exact threshold.** Every realizing Hamiltonian must contain an interaction on at least $m+2$ subsystems in any sum of local terms. More quantitatively, for every sum $G$ of terms acting on at most $m+1$ subsystems,

$$
\|H-G\|\ge \Delta\sqrt{w(1-w)}. \tag{8}
$$

For the uniform dial this lower bound is independent of the number of copies.

Take the same off-diagonal test as in (7). A contributing term must touch $D$ to connect distinct dial positions. It must touch $O$ or $S$ to survive the difference in logical labels. It must also touch every single memory, since missing any leaves orthogonal memory supports across this cut. These requirements already total $m+2$. Thus every term of $G$ has zero contribution, proving (8). This holds even if terms are not individually energy minimizing.

**Attainability.** For (2), conjugate the original Hamiltonian plus separate positive flag penalties by the dial-controlled flips of all $m$ binary flags. The resulting law has terms on at most $m+2$ subsystems and the desired exact code. Thus the threshold in interaction order is sharp for this family, including a separate copy of any one of the three singleton tests. For the bit that singles out 1, the distance in (8) is also sharp when the correction is unrestricted. Extend the construction below (7) using the two constant strings of flags in place of 0 and 1. Give every mismatch energy 2. The diagonal term sees $D$ and $m$ memories, and the $0,h$ coupling still ignores all flags. The correcting block has the same norm.

**Imperfect copies.** Suppose instead that the conditional memories are products $|m_j\rangle=\bigotimes_{a=1}^m |m_{j,a}\rangle$, and for both $j\ne i$ every factor has $|\langle m_{i,a}|m_{j,a}\rangle|\le\delta\le1$. Let $G=\sum_\alpha G_\alpha$ with each Hermitian $G_\alpha$ acting on at most $k$ subsystems for $2\le k\le m+1$. Let $J$ be the sum of the energy spans of terms touching both $D$ and at least one of $O,S$. Then

$$
2\Delta\sqrt{w(1-w)}
\le 2\|H-G\| + J\delta^{m+2-k}. \tag{9}
$$

Each relevant term misses at least $m+2-k$ memories. Projecting $b$ in the test of (7) onto the singleton memory factors at those untouched sites reduces its norm to at most $\delta^{m+2-k}$. As before, the difference of two logical compressions of the term has norm at most that term's energy span. Sum these inequalities. With $H=G$ and fixed $w,k,J$, any fixed overlap strictly below one forces an exponentially small gap as the number of copies grows. Small individual overlaps alone do not give the product estimate for entangled memories.

This obstruction is specific to the coherent code and its fixed subsystem count. It places no comparable restriction on redundant classical records in a larger ground space, on extra mediators, or on a readout made by leaving the ground space. It does not make large-scale quantum measurement impossible.

## Scope and verification

A three-level dial can mediate a coherent control relation by pair contacts in one fixed constraint. The strongest negative test concerns making a perfect separate record while retaining that exact relation and the same restriction on interactions. Dropping coherence, enlarging the allowed ground space, changing the physical partition, or making the memory another mediator may change the answer. None of these results derives a directed action, a first measurement, or a time dimension.

[Trigger.lean](Trigger.lean) checks the amplitude elimination and reversal, corner algebra, scalar gap estimates, ray uniqueness, and scalar cancellation and distance bounds, support counting and product overlap estimates. [check.py](check.py) tests the matrices with exact rational arithmetic at 143 amplitude ratios, including 72 cases in the sharp gap range. It also traces the off-diagonal test to every subsystem support for each singleton and one through eight perfect copies. Operator reductions, projection and norm arguments, and physical interpretations are written proofs outside Lean. The examples have no experimental inputs. No claim of priority or independent peer review is made.
