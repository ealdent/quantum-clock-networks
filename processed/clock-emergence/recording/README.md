# How much of a clock survives its own record?

Private mathematical note for the quantum clock networks project. AI-assisted derivations and formalization. Independent review and priority checks are pending.

A closed graph clock can carry a quantum sequence without giving an observer any record of its position. Recording position has an exact cost in the original constraint. A different, still stationary, law can attain the best possible tradeoff with arbitrarily many redundant memories. Every memory in this optimal example is a **conserved variable**.

There is a positive result too. For a broad symmetric family, records close to optimum disclose the whole graph, even when the labels are shuffled. On a ring this identifies the neighbors of each tick. The construction also works on a cube. Both the success and the failure matter. One can learn which positions go together without learning that one event caused another.

No result below assumes a first position, an ordered list of times, a direction of propagation, a blank register, or a measurement sequence. A graph of allowed couplings, subsystem boundaries, the clock position observable and an energy criterion **are** supplied. The inverse problem conceals that graph from the analyst. Nothing here explains why nature chooses it or those observables.

## 1. What counts as a record?

Take a finite connected undirected graph with $N\ge 2$ vertices and positive edge weights. Count each edge once. Tensor position with a $d$-dimensional internal system. Every edge has a unitary identification $U_{yx}$ of the internal systems at $x$ and $y$, with $U_{xy}=U_{yx}^\dagger$. The Hamiltonian $H_0$ has quadratic form

$$
\langle\psi,H_0\psi\rangle
=\sum_{\{x,y\}}w_{xy}\|\psi_y-U_{yx}\psi_x\|^2 .
$$

Swapping the two names on any edge changes nothing. For the main construction the identifications are consistent around every closed walk. Then $U_{yx}=T_y T_x^\dagger$ for unitaries $T_x$. Changing the common frame changes no result. In the frames $T_x^\dagger$, $H_0=L\otimes I_d$, where $L$ is the weighted graph Laplacian. This is the setting of [the unmarked graph construction, §§700–705](../../../studies/formal/EMERGENCE.md). Its implementation may count both orientations, doubling unweighted costs.

An observer has a separate register $M$. It can be entangled with the graph and internal system. Let $\rho$ be any joint state. A measurement on $M$ has effects $D_m\ge0$ summing to the identity. Define the joint probability table, energy and calibrated coherence by

$$
p_{xm}=\Pr(X=x,m),\qquad E=\operatorname{tr}(\rho H_0),\qquad
C_{xy}=\operatorname{tr}\big[T_y^\dagger\,\rho^S_{yx}\,T_x\big].
$$

Here $\rho^S_{yx}$ is the $(y,x)$ position block after tracing out $M$, and identities on unused systems are implicit. $E$ is an expectation of the *original* operator. It is neither work nor elapsed time. For a guess of position, relabel and group measurement outcomes by the announced vertex, then set $G=\sum_x p_{xx}$. The observer cannot see the separate position outcome.

### Theorem 1. No position record at zero cost

If $E=0$, then for every memory measurement

$$
p_{xm}=\frac{\Pr(m)}{N},\qquad G=\frac1N .
$$

This holds for **every extension** supported in the zero space. It does not require the normalized ground projector. Even inconsistent edge identifications obey this conclusion if their common zero space is nonempty.

**Proof.** Purify $\rho$ with a spectator and denote its slices at vertex $x$ by $\psi_x$. At zero energy each edge gives $\psi_y=(U_{yx}\otimes I)\psi_x$. The squared norms after $\sqrt{D_m}$ are the same at both ends. Connectivity and normalization give the claim. Equivalently, in the consistent case the isometry $Jz=N^{-1/2}\sum_x |x\rangle T_x z$ satisfies $J^\dagger(|x\rangle\langle x|\otimes I)J=I_d/N$. Thus the absence of information holds even against a memory entangled with the encoded internal state. This says nothing about another observer who has direct access to position or the internal register.

### Theorem 2. Exact simultaneous cost of every record table

For any joint state and measurement as above,

$$
\begin{aligned}
E&\ge \mathcal D(p)=\sum_{\{x,y\}}w_{xy}
  \sum_m(\sqrt{p_{xm}}-\sqrt{p_{ym}})^2,\\
|C_{xy}|&\le B_{xy}(p)=\sum_m\sqrt{p_{xm}p_{ym}}.
\end{aligned}
$$

For consistent links **one construction attains all inequalities at once** for every probability table. The first bound alone requires no consistency.

**Proof.** In the common frames set $v_{xm}=(T_x^\dagger\otimes\sqrt{D_m}\otimes I)\psi_x$. Then $p_{xm}=\|v_{xm}\|^2$, $C_{xy}=\sum_m\langle v_{xm},v_{ym}\rangle$, and each edge energy is $w_{xy}\sum_m\|v_{xm}-v_{ym}\|^2$. Apply the reverse triangle inequality and Cauchy–Schwarz. Without common frames, compare $\sqrt{D_m}\psi_y$ directly with $U_{yx}\sqrt{D_m}\psi_x$ for the cost.

For attainment take the mixture $\rho_p=d^{-1}\sum_{m,i}|\phi_{mi}\rangle\langle\phi_{mi}|$ of unnormalized vectors

$$
|\phi_{mi}\rangle=\sum_x\sqrt{p_{xm}}\,|x\rangle T_x|i\rangle |m\rangle ,
\qquad i=1,\ldots,d.
$$

Their total squared norm is $d$. A basis measurement reads $m$. The remaining blocks are exactly $\rho^S_{yx}=B_{xy}(p)T_y T_x^\dagger/d$. This construction also maximizes the full block trace norm. Indeed, after purification each summand in the partial trace is an outer product of two vectors, with trace norm at most their norm product after the partial trace by trace-norm duality. Summing proves $\|\rho^S_{yx}\|_1\le B_{xy}(p)$, with equality here. Perfect memory of position destroys all inter-position blocks available after ignoring the memory. Partial position records need not destroy the entire sequence.

A generic table need not be stationary for $H_0$. Section 4 supplies a simple stationary law for the optimum on symmetric graphs. More generally one can force the above vectors by a tailored positive operator. In each nonempty $m$ sector, delete zero-probability positions by onsite penalties. Connect the supported positions by links enforcing proportional slices $T_x^\dagger\psi_x/\sqrt{p_{xm}}$ equal. A mixture with weights $\Pr(m)$ gives the stated state. This latter construction explicitly encodes the table, may need extra edges and has no explanatory force.

### Reading route information

For the attaining family with uniform positions, $N B_{xy}$ is the overlap of the conditional pointer distributions in square-root coordinates. Suppose two possible link settings give transports $U$ or $V$ between $x,y$ while preserving the table. Restrict to the two-position subspace without distinguishing the endpoints, with success probability $2/N$ under either setting. The trace distance of the two normalized states there is

$$
\frac{N B_{xy}}{2d}\|U-V\|_1 .
$$

Indeed the difference has zero diagonal blocks and adjoint off-diagonal blocks proportional to $U-V$. Its trace norm is twice the norm of one block. For the special probes in the companion study, different reduced words can therefore remain identifiable at any nonzero overlap with sufficiently precise joint data. No efficiency guarantee follows. A known common calibration is essential. This formula compares the constructed family, not every method of encoding a word elsewhere.

If several memory fragments are conditionally independent given position, their overlaps multiply. Perfectly redundant copies of the same noisy label have precisely the original overlap. Counting observers does not tell the two cases apart.

## 2. Sharp price in original ground-space weight

Let $P_0=JJ^\dagger$ and $F=\operatorname{tr}(\rho P_0)$. This quantity is an average over all position pairs, including their phases. For any memory guess,

$$
NF=\sum_m\left\|\sum_x v_{xm}\right\|^2
\ \le\ \left(\sqrt G+\sqrt{(N-1)(1-G)}\right)^2 .
$$

Split the sum inside each norm into the announced position and the rest. Apply the triangle inequality in the direct sum over $m$. The first vector has norm $\sqrt G$. The squared norm of the second is at most $(N-1)(1-G)$ by Cauchy–Schwarz. This bound includes mixed states and arbitrary measurements.

Take $p_{xx}=G/N$ and $p_{xm}=(1-G)/(N(N-1))$ off the diagonal in Theorem 2. This gives equality. For $G\ge1/N$ the announced label is an optimal guess in that construction. For $N=2$, the remaining relative coherence $2F-1$ at equality satisfies $(2F-1)^2+(2G-1)^2=1$.

If the first positive eigenvalue of $H_0$ is $\Delta$, then $E\ge\Delta(1-F)$. The resulting bound is tight on the complete graph with equal weights, where every nonzero Laplacian eigenvalue equals $\Delta$. On a general graph the exact minimum at a requested guess probability is the convex optimization of $\mathcal D(p)$ over nonnegative normalized tables with the required trace and any specified position marginal. Convexity follows from concavity of the geometric mean. Theorem 2 gives both directions of this reduction with unrestricted memory and arbitrary states.

## 3. Exact solution on a symmetric graph

Suppose the weighted graph is vertex transitive, meaning any vertex can be mapped to any other by a weight-preserving symmetry. For $s>0$ define

$$
A=L+sI,\quad R=A^{-1},\quad r_m=R|m\rangle,\quad
a=R_{mm},\quad b=(R^2)_{mm}.
$$

Both $a$ and $b$ are independent of $m$. The inverse has strictly positive entries. For instance write $A=(D+s)I-W$ with weighted degree $D$ and adjacency matrix $W$. The nonnegative geometric series for its inverse connects every pair. Each column has its unique maximum on the diagonal, since a positive maximum elsewhere would contradict $(L+sI)r_m=0$ there.

### Theorem 3. Supporting line and equality cases

Every measurement obeys

$$
G\le a(E+s).
$$

Write $f_m(x)=\sqrt{p_{xm}}$ and $z_m=f_m-f_m(m)r_m/a$. The exact deficit is

$$
E+s-G/a=E-\mathcal D(p)+\sum_m z_m^\top A z_m .
$$

Indeed $Ar_m=|m\rangle$ and $r_m^\top A r_m=a$, so expansion gives the identity. All terms on the right are nonnegative. Equality forces every nonzero column of $p$ to have the same shape after recentering by a graph symmetry,

$$
p_{xm}=q_m\frac{R_{xm}^2}{b},\qquad q_m=\Pr(m).
$$

Conversely every such table attains equality in Theorem 2's construction. Its score and cost are

$$
G_s=a^2/b,\qquad E_s=a/b-s .
$$

For uniform $q_m$ the position marginal is uniform too. If that marginal is required, the weights $q_m$ are uniquely uniform. The coefficient matrix with entries $R_{xm}^2$ is positive definite as the restriction of $R\otimes R$ to the diagonal coordinate subspace. Its row sums equal $b$.

Varying $s$ traces the full optimal tradeoff from blind guessing to perfect guessing, including limits. To see this, for Laplacian eigenvalues $\ell_i$ let $u_i=1/(s+\ell_i)$. By transitivity $a,b,c$ are the averages of $u_i,u_i^2,u_i^3$ respectively. Differentiating yields $G_s'=2a(ac-b^2)/b^2>0$ because the $u_i$ are not constant and Cauchy–Schwarz is strict. Also $E_s'=G_s'/a$. At $s\downarrow0$ the constant mode dominates, giving $(G_s,E_s)\to(1/N,0)$. At $s\to\infty$ the normalized columns tend to the basis vectors, giving $(1,D)$. These limiting tables are themselves achievable. For each intermediate target $G\ge G_s$ the supporting line forces $E\ge E_s$.

## 4. A conserving, stationary counterexample

For any $r\ge1$ pointer registers with $N$ symbols, use the single Hamiltonian

$$
H=H_0-\lambda\sum_x |x\rangle\langle x|\otimes |x\rangle\langle x|_{M_1}
+J_c\sum_{j=1}^{r-1}(I-P^{=}_{M_j M_{j+1}}),
\qquad \lambda=1/a,\quad J_c>0.
$$

The projection $P^{=}$ checks equality of neighboring pointer symbols. The graph term and pointer alignment are separate. This interaction is local to pairs of registers. Implementing a position register as particles spread across physical sites need not make this interaction spatially local.

**Theorem 4.** The normalized projector onto the ground space realizes the uniform optimal table of Theorem 3 for every pointer separately and for all together. All recorded symbols commute with $H$.

**Proof.** In a fixed pointer tuple with first label $m$, the first two terms of $H+sI$ reduce in common frames to $(A-|m\rangle\langle m|/a)\otimes I_d$. The completed square in Theorem 3 makes this positive semidefinite with kernel $\operatorname{span}(r_m)\otimes\mathbb C^d$. The same calculation applies to real and imaginary parts. The remaining penalties vanish exactly for equal tuples. Thus the ground energy is $-s$ and the ground space dimension is $Nd$. An orthonormal basis has amplitudes $R_{xm}T_x|i\rangle/\sqrt b$ at position $x$, with all pointers carrying label $m$. Equal mixing gives exactly the state claimed. Since the law is diagonal in the pointer basis, no symbol changes under its unitary dynamics.

This is an equilibrium model of correlated records. It does **not** generate a causal writing process or fresh memories. The coupling and choice of sector supply the useful correlation. A requirement that a clock measurement actively write a previously uncorrelated diary would reject this example and requires separate assumptions. The example rules out inferring that requirement from redundant agreement, optimality and stationarity alone.

### Theorem 4a. Every near-optimal classical readout admits an equilibrium imitation

This holds for an arbitrary input state and measurement, without assuming the pointer model above. Keep the clock and its internal system, a classical register for the announced guess and any untouched spectator. Write their state in the common frames as

$$
\omega=\sum_m q_m |m\rangle\langle m|\otimes \sigma_m .
$$

Here $\sigma_m$ includes position, the internal system and the spectator. Discard zero-weight terms. Since the measurement acts only on the separate memory, ignoring its outcome preserves the clock state and its old energy. Let $\delta=E+s-G/a$. There is a state $\widetilde\omega$ supported on the ground space of the **same** conserved-pointer Hamiltonian in Theorem 4 with one pointer and a passive spectator, with exactly the original label probabilities, such that

$$
\tfrac12\|\omega-\widetilde\omega\|_1\le\min\{1,\sqrt{\delta/s}\}.
$$

Thus at equality every test on the retained systems and classical pointer has an exact equilibrium explanation. This applies to detectors that were physically active too. It is an indistinguishability statement about their outputs. It does not equate their preparation mechanisms.

**Proof.** Write $K_m=A-|m\rangle\langle m|/a$ and $P_m=|r_m\rangle\langle r_m|/b$. The completed square implies $K_m\ge s(I-P_m)$. Indeed along $r_m$ both sides vanish. For $f\perp r_m$ the residual $f-f(m)r_m/a$ has norm at least $\|f\|$. Apply the identity of Theorem 3 on real and imaginary parts. Tensor with the identity on the other registers. Therefore

$$
\sum_m q_m \ell_m\le\delta/s,\qquad
\ell_m=1-\operatorname{tr}(P_m\sigma_m),\qquad
\delta=\sum_m q_m\operatorname{tr}(K_m\sigma_m).
$$

For each $\sigma_m$ choose a purification and project onto $P_m$, normalizing the result. When $\ell_m=1$ use any state supported there instead. The pure-state trace distance is $\sqrt{\ell_m}$ by the two-vector overlap formula. Discarding the purifying register cannot increase trace distance. Keep the same $q_m$ and combine the projected states. The blockwise distance is at most $\sum_m q_m\sqrt{\ell_m}\le\sqrt{\delta/s}$. Each projected block is a ground state in its label sector. Undo the common frame to return to the original variables.

The imitating state can depend on the experiment and use ground-space degeneracy. It need not be the uniform projector of Theorem 4. The theorem does not simulate coherent tests of a discarded detector, multiple incompatible detector choices from one preparation, or a family of independently forced operations with one fixed preparation rule. Those are ways to ask a stronger question.

## 5. Can the records reveal an unlabeled clock?

Theorem 3 predicts more than the best probability. Suppose every announced outcome has $q_m>0$. The observer has a full table of position and memory, with the two alphabets shuffled independently. They know the model class and that the supporting bound is saturated. They do not know the edges.

### Theorem 5. Recovery of the weighted graph and a stability estimate

Normalize the columns and take **entrywise** square roots,

$$
B_{xm}=\sqrt{p_{xm}/q_m}.
$$

This $B$ is a square matrix of amplitudes, distinct from the pair overlaps in Section 1. Match each column to its unique largest entry. Reorder the columns to put the maxima on the diagonal. Then

$$
B=R/\sqrt b,\qquad B^{-1}=\sqrt b\,(L+sI),
\qquad
\frac{B^{-1}}{\text{common row sum of }B^{-1}}-I=\frac{L}{s}.
$$

The theorem follows directly from the equality conditions and the strict column maxima. This identifies the weighted graph up to common units and simultaneous relabeling. It gives no identification of the unitaries $T_x$, a designated start or an orientation. The assumption of optimality is testable in part. A recovered candidate must be symmetric, have nonpositive off-diagonals, have constant positive inverse-amplitude row sum before normalization and possess the proposed graph symmetries.

For a table with deficit $\delta=E+s-G/a$ and $q_{\min}=\min_m q_m>0$, in the true matching,

$$
\left\|B-R/\sqrt b\right\|_{\rm F}
\le 2\sqrt{\frac{\delta}{s q_{\min}}}.
$$

Indeed $A\ge sI$ gives $\sum_m\|z_m\|^2\le\delta/s$. For $\|f\|>0$, unit $u$ and $t\ge0$, the triangle inequality gives $\|f/\|f\|-u\|\le2\|f-tu\|/\|f\|$. Take $f=f_m$, $u=r_m/\sqrt b$ and $t=f_m(m)\sqrt b/a$. Square and sum. The bound concerns the underlying probabilities. Finite-sample error in the normalized amplitude table must be added separately.

Let $\eta$ bound the resulting total error in Frobenius norm. If twice $\eta$ is smaller than the minimum gap between the largest two entries of each ideal column, the matching remains exact. Let $K=\sqrt b\,\|L+sI\|_{\rm op}$. If $K\eta<1$, the inverse perturbation has operator norm at most $K^2\eta/(1-K\eta)$ by the geometric series for the inverse. If this is below $\sqrt b\,w_{\min}/2$, thresholding negative off-diagonal entries at $\sqrt b\,w_{\min}/2$ in magnitude recovers every edge. These are sufficient conditions using model scales. They can become poor for tiny outcome probabilities, weak edges or very low shifts.

**A prediction on a withheld setting.** For a second alignment strength with all other terms fixed, the new inverse amplitude matrix must be a positive multiple of the original plus a scalar identity. With the overall scale calibrated, the equation $a(s)=1/\lambda$ has a unique positive solution because $a'(s)=-b<0$ and its endpoint limits are infinity and zero. Thus the first graph and new coupling predict the entire second conditional table. Changing a coupling here compares stationary laws. It does not by itself demonstrate a physical intervention by an inhabitant.

**What the detector learns.** A table that passes the test on a simple ring fixes adjacency up to relabeling, leaving rotation and reflection. A table from a cube can pass the same test while disclosing no single cycle of ticks. Observing *only* the redundant pointers in Theorem 4 yields one uniform common label, identical on all such graphs of the same size. To recover the graph the observer needs the joint position information too.

Finally, a classical static preparation can reproduce every position-and-memory table in this family at once by using the same formula for the conditional probabilities. Dephasing the attaining quantum state in position is one explicit imitation. Its old energy is $D$, and all off-diagonal signals vanish. Testing energy or coherences is therefore essential to distinguish this particular imitation. Even passing both tests leaves the stationary conserved-pointer construction intact.

## 6. A six-vertex check and the large-ring limit

Count each ring edge once at unit weight. On the six-cycle with $s=1$, a column of $R$ in cyclic order is

$$
\frac1{40}(18,7,3,2,3,7)^\top .
$$

Thus $a=9/20$, $b=111/400$, $\lambda=20/9$, $G=27/37$, $E=23/37$, and $F=200/333$. The adjacent relative coherence $N C_{x,x+1}=1-E/2$ is $51/74$. The column itself can be checked by multiplying by the cyclic tridiagonal matrix with diagonal three and nearest entries minus one.

As $N$ grows with $s>0$ fixed, $a$ tends to the average of $1/(s+2-2\cos\theta)$ over a circle. The substitution $t=\tan(\theta/2)$ on $(-\pi,\pi)$ gives

$$
a_\infty=\frac1\pi\int_{-\infty}^{\infty}
\frac{dt}{s+(s+4)t^2}=\frac1{\sqrt{s(s+4)}}.
$$

The squared denominator average is $b_\infty=-a_\infty'=(s+2)/[s(s+4)]^{3/2}$, with differentiation justified on compact positive shift intervals. For $\lambda_\infty=\sqrt{s(s+4)}$ the limiting guess probability and nearest-neighbor coherence satisfy

$$
G_\infty=\frac{\lambda_\infty}{\sqrt{\lambda_\infty^2+4}},
\qquad
V_\infty=1-\frac{E_\infty}{2}=\frac2{\sqrt{\lambda_\infty^2+4}},
\qquad G_\infty^2+V_\infty^2=1 .
$$

These are limits of normalized finite-ring experiments. There is no assumed uniform probability measure on an infinite line. The same limit holds at fixed positive coupling by strict monotonicity and convergence of $a_N(s)$ on either side of the unique limiting solution. The finite six-cycle need not obey the limiting circle law.

## 7. Two close mathematical precedents

- [Bagan, Calsamiglia, Bergou and Hillery, *Duality games and operational duality relations*, Eqs. (5) and (9)](https://arxiv.org/pdf/1708.03968) give the same numerical envelope as Section 2 for normalized path coherence in terms of path discrimination success. With $P_d=G$ their upper bound for $X+1/N$ is the right side of our inequality divided by $N$. Our score is ground-space weight, which can be smaller than this absolute-coherence quantity because phases matter.
- [Ilyin, Laptev and Zelik, *Sharp interpolation inequalities for discrete operators and applications*, Eqs. (2.25)–(2.27)](https://arxiv.org/pdf/1407.0675) already give the scalar infinite-line extremum $\sqrt{E(4-E)}/2$ at fixed squared difference norm $E$, using Green functions. This is exactly the limiting curve in Section 6 on $0\le E\le2$.

The aggregate tradeoff and the infinite-line function should not be presented as discoveries here. The finite record problem, conserved-pointer realization, quantitative imitation and inverse problem need a separate prior-art assessment.

## 8. Proof coverage

| File | What the checker establishes |
|---|---|
| [GraphRecords.lean](GraphRecords.lean) | For arbitrary common-frame vector arrays on a positive weighted graph, zero energy forces constant amplitudes and chance guessing. Square-root amplitudes simultaneously minimize energy and maximize absolute scalar overlap for a fixed table. |
| [Visibility.lean](Visibility.lean) | The sharp aggregate bound used in Section 2 for arbitrary normed-space columns, and the real symmetric equality family with explicit mass, guess and score. |
| [Resolvent.lean](Resolvent.lean) | Positive graph form, column residual identity, off-kernel gap, weighted simulation estimate, supporting inequality and proportional-column attainment under the weak resolvent equations and common diagonal hypotheses. |
| [verify.py](verify.py) | Standard-library rational checks on 68 graph/shift pairs, covering cycles and complete graphs of sizes 3 through 10 and a cube at four shifts. Checks exact sector positivity, kernel vectors, saturation, and graph reconstruction with permuted columns and a nonuniform prior. |

The reductions from quantum operators to arrays, the full block trace norm bound, stationarity and degeneracy of the coupled Hamiltonian, purification and trace-distance argument for imitation, transitivity consequences, stability of inversion, and limiting calculations are written arguments. The Lean proofs do not establish the entire physical model end to end. The rational tests are checks of examples. None of this is a priority claim.

To reproduce, use Lean 4.24.0 and the cached dependencies pinned in the repository's cycle-obstruction formal project. From this directory, with the matching Lean executable on the path, run

~~~sh
export LEAN_PATH=$(printf "%s:" "$PWD"/../../../papers/cycle-obstruction/formal/.lake/packages/*/.lake/build/lib/lean)
for src in GraphRecords.lean Visibility.lean Resolvent.lean
do
    lean --trust=0 -DwarningAsError=true "$src" || exit 1
done
python3 verify.py
~~~

The twelve printed declarations use only propositional extensionality, classical choice and quotient soundness.
