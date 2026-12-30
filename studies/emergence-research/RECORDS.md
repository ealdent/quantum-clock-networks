# Can an observer infer time from the answers alone?

**Main result of this investigation.** Give an observer a set of binary tests and the probabilities of the strings of answers when the observer chooses tests from that set. Remove all dates. In the model below the observer can recover a common time scale, the questions as operators, the state, and the generator on the part of the universe reachable by the questions. There is a choice of origin, unit and orientation. Choosing the other orientation conjugates the complex realization.

This holds for a **unique ground state**, even without a gap. In a common case [three successive tests suffice](THREE.md), with a sharp error law for [fixed and adaptive experiments](REPEAT.md). Just **two** can already decide whether the conditional state changes. For a general stationary state, *every possible sequence of answers* can leave that decision open.

These are candidate results. They address the operational meaning of the projection construction in `pending/time-gauge/questions` at `663f3bc`. That work starts with an operator family. Its `Unchanged.history_kept` compares inner products for every pair of input vectors in a solution description. A laboratory supplied only one state and real answer frequencies has much less information at the outset.

## 1. What the observer gets

A label names a repeatable choice of question. Every trial starts in the same state. The data are the probabilities

$$
 p(a_1,\ldots,a_m\mid j_1,\ldots,j_m)
   =\|P_{j_m}^{a_m}\cdots P_{j_1}^{a_1}g\|^2,\qquad
 P_j^+=P_j,\qquad P_j^-=I-P_j. \tag{1}
$$

The $P_j$ are orthogonal projections, $g$ a unit vector. This is the Lüders update including within degenerate subspaces. One may ask for a label again, ask labels in either order, or omit a measurement. There is no access to the output state, phases, interference between schedules, ancillary quantum systems or other preparations. A depth counts the maximum number of tests on one preparation. We first consider exact probabilities for every requested experiment. Sampling error and access to only finitely many labels are separate restrictions.

**The order of the interventions in (1) is specified.** The order of the labels on the proposed clock is unknown. A table of ordered interventions already contains an operational notion of succession. There is no claim to have obtained occurrences from a timeless list of facts. Arbitrary state updates, or a classical machine storing all previous questions with permission to compute the next response, fall outside the theorem. Even in the stipulated model, the probabilities alone cannot establish that an event actually took place.

Here are the physical assumptions for the first theorem.

* $U_t=\exp(-itH)$ is strongly continuous on a complex Hilbert space. $H$ is nonnegative and $\ker H=\mathbb Cg$. A time-independent shift sets the ground energy to zero.
* All the translated questions occur. First assume a known translation of labels, with $P_{j(t)}=U_tP_jU_t^*$. No dimension, upper energy bound, energy gap, nonresonance assumption, or tensor decomposition is given.
* For **unlabelled time**, we instead assume that all settings are the image of one orbit $P_t=U_t P U_t^*$ for real $t$. The label may repeat. We do not know the parametrization. Section 4 handles that case.

## 2. From real probabilities to complex products

**Theorem A.** At a known translation of labels, equality of (1) for all lengths through $n$ implies equality of

$$
             \langle g,P_{j_1}P_{j_2}\cdots P_{j_m}g\rangle
                    \qquad(1\le m\le n)                       \tag{2}
$$

between any two such models. Both the real and the imaginary parts are fixed. Products in (2) go in the written order, independent of the convention for the list of interventions in (1). The result uses spectra in one variable at a time. In particular it includes exact degeneracies above the ground and continuous spectra accumulating at zero.

**Step 1. Measuring a sum of orders.** Define $T_A X=AX+XA$. For a projection $A$,
$$
              T_A X = X+AXA-(I-A)X(I-A).
$$
The three terms are a skipped test, a yes and a no. Hence the expectation of every $T_{A_1}\cdots T_{A_m}I$ is available to depth $m$. The alternation of signs takes place in classical data processing. For sign observables $2A-I$ the corresponding *normalized* anticommutator arises directly from scoring the two outcomes by opposite signs.

**Step 2. Separating two orders.** Pair corresponding operators in the two models. Write $\phi,\psi$ for the expectations and $\ell=\phi-\psi$. For bounded products or linear combinations $X,Y$ whose individual expectations agree, put
$$
       f(t)=\ell(X_tY),\qquad h(t)=\ell(Y_t X).
$$
Each is the Fourier transform with positive sign of a finite complex measure on $(0,\infty)$. For example
$$
  \phi(X_tY)=\langle X^*g,e^{itH}Yg\rangle
            =\phi(X)\phi(Y)+\int_{(0,\infty)} e^{itE}
                     \langle X^*g,d\Pi(E)Yg\rangle .
$$
The only atom at zero factors because the ground space is one dimensional. It cancels between models. The spectral integral uses finite measures by Cauchy–Schwarz on partitions. Stationarity gives $\ell(YX_t)=h(-t)$. Thus either one of the identities
$$
             \ell(X_tY+YX_t)=0\quad\text{or}\quad
             \ell(X_tY-YX_t)=0\quad\text{for all }t             \tag{3}
$$
implies $\ell(XY)=\ell(YX)=0$. Indeed the measures for $f(t)$ and $h(-t)$ are carried by disjoint half-lines. Fourier uniqueness applies even when their closed supports meet. For reconstruction within one model, the known product of lower expectations supplies the zero atom before the two open half-lines are separated.

**Step 3. All iterated commutators.** For a bracket expression $B$ in $m$ primitive letters $P_j$, define
$$
          S_B X=BX-(-1)^m XB.
$$
Left and right multiplication commute. Direct expansion gives $[S_A,S_B]=S_{[A,B]}$. Starting with $S_{P_j}=T_{P_j}$ builds $S_B$ by subtractions of experimentally available compositions, with total depth $m$. In particular $S_B I=2B$ for odd $m$.

Induct on total length $n$. For odd $n$ this already recovers every single bracket of length $n$. For even $n$, consider $[P_j,B]$ with $B$ of length $n-1$. Applying $T_{P_j}$ to $S_B I$ gives the **sum** of orders. Translate $P_j$ by every $t$ and use step 2. Both lower expectations agree by induction. The difference of orders is now known too. The Jacobi identity
$$
        [[A,B],C]=[A,[B,C]]-[B,[A,C]]
$$
reduces every other bracket to these by decreasing the size of its left factor. The base $n=1$ is immediate.

**Step 4. Products of brackets.** At fixed total length $n$, induct on the number of bracket factors. One factor is done. To move the first factor past the rest, subtract the two orders. The product rule for a commutator gives terms with one fewer factor, because each term replaces a pair of brackets by a single bracket. Their expectations already agree. The same holds after translating the whole first factor by $t$. The difference version of (3) now gives agreement of the product. Both individual lengths are below $n$. Taking all factors primitive proves the theorem.

The proof is constructive given exact Fourier data. It makes no bound on conditioning of spectral separation from a finite observation window.

## 3. What gets reconstructed

Let $\mathcal C$ be the closed complex span of $g$ and all words in the projections applied to $g$. Inner products on this span are expectations of words with one part reversed. From (2) at all depths the map taking words to the corresponding words in the other model preserves every Gram matrix. It descends through all linear dependencies and extends by continuity to a unitary between these cyclic spaces. The map intertwines each question by left multiplication. On a word, $U_t$ translates every letter and fixes $g$. Thus the same unitary intertwines the translation groups and, by Stone's theorem, their generators with their domains. Orthogonal spectators cannot be inferred.

If the reference cyclic dimension is $d<\infty$, depth $2d$ suffices even against a larger rival. Words through length $d-1$ span the reference cyclic space, since a level without growth is invariant. The Gram matrix through word length $d$ uses moments through $2d$. It certifies the same failure of growth in the rival. [The three-test theorem](THREE.md) gives a much lower sufficient depth for a large class and also treats alternatives without the spectrum condition.

On $S=P\mathcal C$, finite dimensional and contained in $\mathrm{Dom}(H)$, put $h=PH|_S$, $p=\|Pg\|^2>0$, $u=Pg/\sqrt p$. Parallel comparison of the yes spaces gives the relative state $e^{-ith}u$, with the conventions of [the comparison study](COMPARISON.md). The lifted product of successively closer projections is the operational definition of this comparison. In the co-rotating frame it uses $P e^{itH}|_S=I+ith+o(t)$ in norm, and the product limit follows by telescoping. Transporting the actual projection of $g$ back to the reference gives the opposite sign. In particular the predicted probability in the initially absent subspace is
$$
               D(t)=1-|\langle u,e^{-ith}u\rangle|^2 .              \tag{4}
$$
It is fixed by the above reconstruction. A different comparison convention defines a different observable. These statements do not automatically establish a self-adjoint compression or a projection product limit for an arbitrary infinite-rank unbounded problem.

## 4. Erasing the dates

**Theorem B.** Suppose each proposed clock covers the supplied labels. For some depth $N\ge2$, possibly unlimited, retain (1) through that depth. Each label has a profile consisting of all entries in which it is inserted at one specified slot, with arbitrary choices at the other slots. Equal profiles are interchangeable to the tested depth. Give this space of profiles the topology of pointwise convergence. Assume just strong continuity and a stationary vector here.

There are two cases.

1. If $v_t=P_tg$ is constant, every label acts on $g$ in the same way. The yes vector is fixed by every projection and the no vector is killed by every projection. Repeating any test gives the first answer forever. The record has no clock contrast.
2. Otherwise **any two time parametrizations of the full profiles agree up to one affine change** $t\mapsto b+ct$, $c\ne0$. This holds even when two-test statistics repeat sooner than the profiles. With any finite number of retained answers it is a claim about the corresponding profiles.

**Proof.** In either model the two-test identity
$$
 2\operatorname{Re}\langle v_i,v_j\rangle
 =\Pr(+_j)+\Pr(+_i,+_j)-\Pr(-_i,+_j)                          \tag{5}
$$
gives a common metric quotient of the labels with distance $\|v_i-v_j\|$. Labels with identical profiles have distance zero. The two coarse curves $f,g_1$ in the quotient are continuous, nonconstant and homogeneous under translation of both arguments. The [metric ruler theorem](RULER.md) gives $f(t)=g_1(b+ct)$, with the origins aligned to any selected match of full profiles.

Let $F,G$ be the two curves of full profiles. All their coordinates are continuous by strong continuity and boundedness of the projections. In each model equality of full profiles persists under shifts. To check this, shift the other slots back by the same amount and use stationarity of the entire probability. The period set of $g_1$ is countable, by local injectivity on short arcs. For each such period $k$ form
$$
       C_k=\{t:F(t)=G(b+ct+k)\}.
$$
These closed sets cover the line because every profile occurs, and a match must also match the coarse curve. Any two of the $C_k$ that meet are identical by persistence under shifts. A real interval cannot be partitioned into countably many disjoint nonempty closed sets (Sierpiński). Hence $C_0$ is the whole line. This argument requires no continuity of a chosen relabelling, and no operator-norm continuity. [Formal proof](ModularTime/ProfileRuler.lean).

If $c<0$, replace the second realization by its complex conjugate while reversing its argument. The positive generator becomes $|c|\overline H$ after rescaling. At positive $c$ only the rescaling and a change of origin are needed. Each ordered experiment can now replace its labels one slot at a time by the aligned labels without changing (1). Apply Theorem A. At full depth this recovers the cyclic realization in section 3 up to a common unitary or antiunitary, a shift and a time unit. Any two labels with identical profiles act identically on that space. Indeed permit both choices as two copies of the same translated label in Theorem A. Their profiles remain equal at every shift. All words agree on replacing either copy in any slot, so all matrix elements between cyclic words agree.

What survives the ambiguity includes $D(t)$ as a function of relative duration. A lapse count after an exact recurrence, the overall energy offset, an absolute unit or a preferred complex convention do not follow. No time parametrization is inferred from a discrete list here. The real line and translations are a **model assumption**. The uniqueness is an inverse result within that class.

## 5. A two-measurement decision about change

For this decision one can allow a degenerate ground as long as the prepared vector is a ground vector. Write $v=Pg$, $p=\|v\|^2>0$. Define
$$
 F(t)=\langle v,e^{-itH}v\rangle,\qquad
 L(t)=\Pr(+_0,+_t)=\|P e^{itH} v\|^2 .
$$
Equation (5) determines $\operatorname{Re} F$ and the ruler gives the time parameter. In fact only the two-test profiles are needed. Since $H\ge0$, the cosine transform uniquely specifies the spectral measure of $v$ on $[0,\infty)$. Even reflection followed by Fourier uniqueness proves this including the mass at zero. Thus $\operatorname{Im}F$ is fixed in one orientation.

For $v\in\mathrm{Dom}(H)$ the following expression is the squared speed of the conditional ray whenever the comparison of section 3 is defined:
$$
  \boxed{\quad
    \operatorname{Var}_u(h)=
       \lim_{t\to0}
          \frac{L(t)/p-|F(t)/p|^2}{t^2}.
      \quad}                                                   \tag{6}
$$
The numerator is the squared norm of the part of $P e^{itH}u$ perpendicular to $u$. Differentiate the vector before taking the squared norm. The right side vanishes precisely when $u$ is an eigenvector of $h$, hence precisely when the whole conditional ray is still. No third or fourth energy moment is required.

Equivalently, let $M=\int E\,d\mu_v(E)$, $Q=\int E^2\,d\mu_v(E)$ and $B=\lim_{t\to0}(p-L(t))/t^2$. Then
$$
 \operatorname{Var}_u(h)=\frac{Q-B}{p}-\frac{M^2}{p^2}.
$$
If the source is only an eigenvector, first shift its energy to zero. The real part determines the measure of $|E|$, hence $Q$ and $M_*=\int |E|\,d\mu_v$. Replacing $M^2$ by $M_*^2$ gives an observable **lower** bound, clipping at zero. Using $M^2=0$ instead gives an upper bound. Coherently pairing a model with its conjugate achieves that upper endpoint with the same classical records at every length. See [the exact interval](THREE.md).

A one-test probability is constant. At $p=1/2$ a rank-one yes space can be still while the rank-two spaces in section 4 of [the three-test study](THREE.md) change. Even at fixed rank two one may take the direct sum of the rank-one example with a spectator in the yes space. Thus the decision in (6) really does need two interventions. It needs more than one chosen time separation.

## 6. Laboratory and mathematical limits

* The labels in (1) may be queried out of order. For a single orbit in finite dimension each probability is a real analytic function of the dates. Exact data on a nonempty open chronological set determine the function everywhere by analytic continuation, when the argument is already calibrated and both candidate models are analytic. This observation supplies no stable continuation algorithm. The general unbounded theorem uses arbitrary orders.
* The arguments concern compatible **families** of interventions. A supply of one stationary copy with no means to choose or repeat measurements is a different problem. Nor do the data force the experimenter to use a unique clock. See [the selection obstruction](CHOICE.md).
* A tiny high-energy admixture can dominate a variance. Precision statements need a specified energy bound or a restriction on what must be predicted. The [long-record error law](REPEAT.md) addresses finite histories of test outcomes. It does not make the derivative in (6) uniformly stable.
* Arbitrary stationary mixed states are not covered by Theorem A. A mixed input and its Lüders probabilities can be treated by purification for the [three-test theorem](THREE.md), with its own hypotheses. At a degenerate ground the factorization in step 2 can fail even for a pure state. For example with $H=0$, conjugating all projections and $g$ preserves every probability. A pair with nonreal $\langle P_i g,P_jg\rangle$ changes its complex product. Nonconstant decoupled sectors can be added.

## 7. Prior art and novelty boundary

* [Dressel et al., Eq. (8) and following](https://arxiv.org/pdf/1805.00667#page=4) give the nested (anti)commutator measurement identities for observables squaring to identity and suitable instruments. [Hernández-Gómez et al.](https://doi.org/10.1103/PhysRevResearch.6.023280) study extracting temporal information by projective tests. Step 1 uses established measurement algebra.
* [Haehl et al., Lemmas 1–3, pp. 17–20](https://arxiv.org/pdf/1706.08956#page=19) relate ordered thermal correlators to nested commutators and explicitly set aside singularities where frequencies in a subset sum to zero. [Chaudhuri et al.](https://arxiv.org/abs/1810.03118) develop the spectral representation on multiple time folds. The use of a causal basis, generalized fluctuation–dissipation relations and one-sided vacuum spectra has substantial prior art. Our proof starts with only one kind of ordinary projective instrument, uses the odd/even action, and treats exact ground returns recursively. It does not take a limit inside a singular thermal inverse.
* [Cotler, Schuster and Mohseni](https://arxiv.org/abs/2208.02256) prove resource separations with restrictions on experimental access. Theorem A is an identifiability statement with access to all indicated labels and exact probabilities. It supplies no efficient protocol for an unknown many-body unitary available only in one direction.
* [Rall and Wolf](https://arxiv.org/abs/2501.10118) and [Peruzzo et al.](https://arxiv.org/abs/2509.24636) analyze inference from time series of expectations and accessible subspaces. Our one-point expectations can be completely flat. The extra information is in the chosen sequences. Gram reconstruction of a cyclic representation and uniqueness of the generator from the unitary group are standard.
* The relational meaning of two-time measurements depends on the operations allowed. See [the primary literature comparison](RELATIONAL.md#3-what-a-two-time-probability-means), in particular [Höhn, Smith and Lock](https://arxiv.org/abs/1912.00033) and [Burgarth et al. on Zeno transport](https://doi.org/10.1103/PhysRevA.88.042107). Our protocol supplies controlled interventions and fixes the rule for identifying spaces at different readings.

The candidate contribution is the exact chain from an unlabelled response table to a cyclic quantum realization, in particular depth-preserving reconstruction with singular returns, the lifting of the clock metric to all profiles and the sharp three-test and precision results in the linked notes. This is a priority assessment with incomplete coverage. See the [Consensus log](CONSENSUS.md), especially C348–364 and the wider searches starting at C382.

## 8. Proof guide

* [Lueders.lean](ModularTime/Lueders.lean) `Words.lueders` proves the ordered-word implication for an arbitrary ring with a pair of additive complex functionals obeying the stated one-variable spectral condition. [OrderedRecords](ModularTime/OrderedRecords.lean) is the double induction. [OneSided](ModularTime/OneSided.lean) and [PositiveFrequency](ModularTime/PositiveFrequency.lean) prove the Fourier separation using real finite measures and the characteristic-function uniqueness theorem in Mathlib. They allow accumulation at zero.
* [FiniteVacuum](ModularTime/FiniteVacuum.lean) `Words.finite_records` instantiates the result for two finite matrices, with possibly different dimensions and simple bottom energies. The hypotheses on the data are equalities of entries of actual products for the two outcomes. Self-adjoint idempotence is used to interpret them as probabilities. The proof works algebraically without needing it.
* [ProfileRuler](ModularTime/ProfileRuler.lean) `Ruler.refine_dial` and [Sheets](ModularTime/Sheets.lean) `Ruler.no_switch` prove the refinement of the metric theorem, including the closed-partition argument. The general spectral theorem supplying the matrix coefficients, application to the space of profiles, cyclic completion, Stone's theorem and the derivative interpretation of (6) are written arguments.
