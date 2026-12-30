# When three successive measurements determine every longer record

**Candidate theorem.** Under a visibility condition on one proposed realization, the probabilities of yes/no strings through length three determine the probabilities of all strings. There is no dimension bound on the competitor. Even if the competitor has no Hamiltonian, every complex ordered amplitude differs by the same mixture of the original amplitude and its conjugate.

Three is sharp even for clocks with the same known four-level Hamiltonian and a simple ground state. Two suffice to decide whether a ground-clock history changes. The third can be necessary to find **how** it changes. [The two-test decision](RECORDS.md#5-a-two-measurement-decision-about-change) · [Finite errors](REPEAT.md) · [Feedback](FEEDBACK.md)

## 1. The conditions

Use a unit vector $g$ and any family of orthogonal projections $P_i$. A mixed competitor may be purified, taking the same operators tensored with identity. Use (1) of [the records study](RECORDS.md). The experimenter can repeat a question, choose orders freely and count failures. Allow a dummy label $e$ with $P_e=I$ in both models, which just skips a question. Set
$$
          v_i=P_i g,\qquad a_{ij}=P_i v_j,\qquad w=ig,\qquad
          (x,y)=\operatorname{Re}\langle x,y\rangle .
$$
Here $i$ in $ig$ is the imaginary unit. In particular $v_e=g$. Make two assumptions **only on the reference**.

1. The closed real span $K$ of the $v_i$ is the real hyperplane $w^\perp$. All $v_i$ already lie in this hyperplane by self-adjointness.
2. Join non-dummy labels when
   $$
     c_{ij}=(a_{ij},w)=\operatorname{Im}\langle v_i,v_j\rangle\ne0 .
   $$
   The graph is connected, has at least two vertices, and connectivity means by finite paths.

There is no assumption here of stationarity, a clock, or even a topology on the labels. The classical data are probabilities for every indicated string with at most three tests. For pure input write $Z(M)=\langle g,Mg\rangle$ for a product $M$ of any length in the yes and no projections. Use primes on the competing model.

**The conclusion.** There is a real-linear isometry $W$ of the entire reference space into the competing space such that
$$
              Wg=g',\qquad WP_i=P_i'W\quad\text{for every }i .
              \tag{1}
$$
All predicted probabilities agree, including for sequences chosen from previous answers. There is one scalar $-1\le c\le1$ for all words such that
$$
  \boxed{\quad Z'(M')=\operatorname{Re}Z(M)+ic\,\operatorname{Im} Z(M)
     =\frac{1+c}{2}Z(M)+\frac{1-c}{2}\overline{Z(M)}.\quad}       \tag{2}
$$
All $c$ occur. Take the orthogonal sum of the original model and its conjugate and choose $g'=(\sqrt{(1+c)/2}\,g,\sqrt{(1-c)/2}\,\bar g)$. The setting acts separately on each summand. If one asks only for classical records there is no way of learning this scalar, however long the records.

## 2. Proof from the probabilities

**Real Gram matrices.** Equation (5) in [the records study](RECORDS.md) yields $(v_i,v_j)$. For clarity let
$$
      b_{jk}(x)=\|P_kP_jx\|^2+\|P_kx\|^2-\|P_k(I-P_j)x\|^2
               =2(P_jx,P_kx).
$$
For $x=g,P_i g,(I-P_i)g$ all terms are record probabilities. With $R_{ijk}=(v_j,P_i v_k)=R_{ikj}$,
$$
 t_i(j,k)=\tfrac12[b_{jk}(g)+b_{jk}(P_i g)-b_{jk}((I-P_i)g)]
         = R_{jik}+R_{kij},\qquad
 R_{ijk}=\tfrac12[t_j(i,k)+t_k(i,j)-t_i(j,k)] .
$$
In particular $(a_{ij},a_{ik})=R_{ijk}$ and $(v_j,a_{ik})=R_{ijk}$. One more cross term, with the two indices exchanged, is crucial:
$$
 2(a_{ij},a_{ji})
    =\|P_iP_jg\|^2 + \|P_iP_jP_i g\|^2-\|P_iP_j(I-P_i)g\|^2 .    \tag{3}
$$
To check it, expand the last squared norm, then drop an outer $P_i$ against a vector already in its range. The use of both yes and no histories in (3) avoids a four-measurement requirement.

**One map per question.** For a fixed real test $i$, the full Gram matrix of the combined family $(v_j,a_{ij})_j$ is now fixed. The family spans densely over the reals. It contains the first family and at least one $a_{ij}$ with nonzero component along $w$. Matching all these vectors to their primed counterparts gives a real-linear isometry $W_i$ on the entire reference. It intertwines $P_i,P_i'$ because $P_i v_j=a_{ij}$ and $P_i a_{ij}=a_{ij}$.

**All maps agree.** $W_i,W_j$ agree on $K$. For an edge take $x=a_{ij}$ and $y=a_{ji}$. Then $x+y\in K$ by antisymmetry of $c_{ij}$. Equation (3) says $(W_i x,W_j y)=(x,y)$. As $W_i(x+y)=W_j(x+y)$, subtracting inner products gives $(W_i x,W_j x)=\|x\|^2$. Hence $W_i x=W_j x$. This adds the missing direction to $K$. Connectivity proves (1).

**Only one scalar survives.** For every $v_i$, $(W v_i,ig')=0$. For every $x$ in the reference, $(W x,ig')=(Ww,ig')(x,w)$ by continuity and the orthogonal splitting. Also $(W x,g')=(x,g)$. This proves (2) with $c=(Ww,ig')$ by applying it to $x=Mg$. A real isometry suffices for every outcome norm.

[Lean proof](ModularTime/ThreeTomography.lean) `Three.three_tomography`. The proof covers arbitrary complete inner product spaces and finite paths on the full label set. [AccessGram](ModularTime/AccessGram.lean) recovers the entries, [RealGraph](ModularTime/RealGraph.lean) constructs an isometry via the closed graph of a relation, [ThreeRecords](ModularTime/ThreeRecords.lean) makes it common, and [AllLengths](ModularTime/AllLengths.lean) proves propagation. The finite lists in Lean put the last test at the head.

## 3. Which clocks satisfy the test?

Suppose $H$ has a stationary eigenvector $g$ and subtract its energy. Then $v_t=e^{-itH}v$ for $v=P g$. In $d$ dimensions it suffices that the energies are simple, the $d-1$ nonzero energies have distinct **absolute** values, and $v$ has a nonzero entry at every level. The excited parts of $v_t$ span all $2d-2$ real directions by linear independence of the corresponding cosines and sines. The function
$$
                 \operatorname{Im}\langle v_s,v_t\rangle
                   =-\sum_{E\ne0} |v_E|^2\sin(E(t-s))
$$
is nonzero on an interval. The allowed differences and their negatives therefore generate a neighborhood of zero, hence the whole line under addition. This proves both conditions.

**Only $2d-2$ generic dated settings are needed for this conclusion.** Add $g$ from the skip label. A determinant of their real coordinates is analytic and nonzero somewhere by the spanning argument. The pairwise edge failures are also null by analyticity. This result identifies the response on the *tested* settings. Recovering all untested dates from a finite set requires more input. Durations need not be known to the learner for the finite-set result.

The conditions are generic in a finite-dimensional simple spectrum with no reflected pair about the occupied energy, for any fixed nonzero proper projection rank. Indeed each component is a nontrivial real analytic function of a unitary conjugating the projection. One can include the balanced combination of $g$ and any selected energy line in the range and place the remaining range vectors perpendicular to both. Thus each component's zero set has Haar measure zero. A specific proposed clock still needs checking. The qualitative argument gives no uniform lower bound on the conditioning of these frames.

The rank condition on the **vectors** also works in a continuous ground spectrum when $v$ is cyclic for $H$ in the relevant space. If a vector $x$ is real-orthogonal to every $v_t$, the complex measure $\langle x,d\Pi(E)v\rangle$ has transform of zero real part. Reflection puts its conjugate on the opposite half-line. Fourier uniqueness forces zero away from the origin. Orthogonality to the excited orbit then leaves $x$ proportional over the reals to $ig$ for a simple ground. Similarly the sine part of the autocorrelation cannot vanish identically if $v$ has excited weight. Continuity again gives the interval of edges. These arguments extend to mutually singular reflected excited measures.

**A spectral promise can fix $c$.** If the whole line is available in matched positive units and both sources are ground states, (2) applied to the two-point function leaves no negative-energy weight. Thus $c=1$ whenever the reference has nonzero excited weight. More generally suppose $g'$ is the only occupied-energy eigenline in the competitor and both families are stationary orbits with the same time parameter. The isometry $W$ intertwines their groups. Indeed $U'_s W U_{-s}$ is another isometry with (1), and agreement on every $v_j,a_{ij}$ for one active $i$ forces uniqueness. Consequently $W(ig)$ is a fixed unit vector real-orthogonal to $g'$, so is $\pm ig'$. Now $c=\pm1$. The identities on the spanning vectors show $W$ complex-linear or conjugate-linear respectively since the projections commute with multiplication by $i$.

## 4. Why two cannot tell the whole history

Use
$$
 H=\operatorname{diag}(0,1,2,3),\quad g=e_0,\quad
 u=(1,1,1,1)/2,\quad w_1=(e_1-e_2)/\sqrt2,\quad w_2=(e_2-e_3)/\sqrt2 .
$$
For $a=1,2$ project onto $\operatorname{span}\{u,w_a\}$ and translate as before. Both have $p=1/4$ and $Pg=u/2$. Their two-yes probability is
$$
 \frac14\left(\left|\frac{1+z+z^2+z^3}{4}\right|^2
                  +\frac{|1-z|^2}{8}\right),\qquad z=e^{it}.
$$
The shift of the two nonzero entries of $w_a$ only multiplies one amplitude by $z$. All two-answer laws follow from this, the identical real Gram function and (5) of [the records study](RECORDS.md). Yet the all-yes probabilities at $0,2\pi/3,4\pi/3$ are respectively
$$
                    \frac{31}{1024},\qquad\frac{85}{1024}.
$$
One check is to put $z=e^{2\pi i/3}$ in $M_a=V_a^*\operatorname{diag}(1,z,z^2,1)V_a$, $V_a=(u,w_a)$, and evaluate $\|M_a^2 e_0\|^2/4$ with $1+z+z^2=0$.

The relative Hamiltonians in these two bases are
$$
 h_1=\begin{pmatrix}3/2&-1/(2\sqrt2)\\-1/(2\sqrt2)&3/2\end{pmatrix},
 \qquad
 h_2=\begin{pmatrix}3/2&-1/(2\sqrt2)\\-1/(2\sqrt2)&5/2\end{pmatrix}.
$$
Thus the squared speeds agree at $1/8$, as required by the two-test decision, but
$$
  D_1(t)=\sin^2[t/(2\sqrt2)],\qquad
  D_2(t)=\tfrac13\sin^2[\sqrt{3/2}\,t/2] .
$$
At its best the first history becomes perfectly distinguishable from its initial state. The second never exceeds one third in this test. This discrepancy persists with exact dates and zero error on **all** pairs.

## 5. When two suffice for the entire realization

There is a useful opposite result for a ground state and full date access. Let $v=P g$ be cyclic as above in a finite simple spectrum, and suppose the positive energy differences $E_j-E_i$ for $i<j$ are all distinct, including those from zero. Then **two tests recover the cyclic realization even against arbitrary ground-state competitors**. First recover the energies and masses $m_j=\|\Pi_jv\|^2$ from the real two-point function. Choose the basis $b_j=\Pi_j v/\sqrt{m_j}$. There can be unobserved directions in the rival. The Fourier coefficients of $L(t)=\|P e^{itH}v\|^2$ away from zero give every off-diagonal entry of the compression $C_{ij}=\langle b_i,P b_j\rangle$ times $\sqrt{m_i m_j}$. Every diagonal is then fixed by $C\sqrt m=\sqrt m$.

The reference $C$ is a projection, so the rival compression must also be one. For the inclusion $V$ of these lines,
$$
  [(I-VV^*)P V]^*[(I-VV^*)P V]= C-C^2=0.
$$
Thus no omitted directions couple to them. The mass at zero is $p^2$, forcing the projected zero-energy part of $v$ to equal $pg$ even if the rival has a larger ground space. The lines contain the source and reduce the entire family. This explains the importance of coinciding energy gaps in section 4.

## 6. The exact ambiguity in a changing state

Return to the full orbit, with assumptions of section 1 and stationary competing models in one calibration. Shift the energy of the initial eigenvector to zero. Write $u=Pg/\sqrt p$ and $Z(t)=\langle u,e^{-ith}u\rangle$ with $h$ the compressed Hamiltonian. Assume the parallel product limit of [the records study](RECORDS.md) in both realizations. Then (2) applies to the survival amplitude as well, by taking the limit of products between the initial and final projection of the stationary vector and dividing by $p$. In particular the **complete possible family** of signals is
$$
       \boxed{\quad D_c(t)=1-|Z(t)|^2+(1-c^2)(\operatorname{Im}Z(t))^2,
                     \qquad -1\le c\le 1.\quad}                 \tag{4}
$$
One value of $c$ must work simultaneously at every date. For attainment use $H\oplus(-\overline H)$ on the two sectors of the construction in section 1. The ground-state promise is generally lost. At the derivative level the squared speed increases by $(1-c^2)\langle u,h u\rangle^2$.

**The same records can fit no motion and perfect motion.** Take $H=\operatorname{diag}(0,1)$, $g=e_0$, $P$ the projector on $(e_0+e_1)/\sqrt2$. The conditional space is a single ray and $Z(t)=e^{-it/2}$. At $c=0$ the realization with two sectors has $D_0(t)=\sin^2(t/2)$. At $t=\pi$ the change is perfectly distinguishable, although **every record at every length agrees**. If one wants the same dimension, same rank of reading, same generator and same actual operators in the two descriptions, keep the direct sum and prepare either the first ground-line vector alone or their balanced superposition. Both are pure stationary vectors of the total generator. They lie in the same degenerate energy eigenspace.

This is an operational distinction between inference of a conditional history under a spectral promise and certification of change from unrestricted stationary records. The name of the clock, the full table of outcomes and even a fixed comparison prescription can be insufficient.

## 7. Prior work and scope

A realification and conjugation ambiguity is familiar from correlation experiments. [Chen, Mančinska and Volčič](https://arxiv.org/abs/2512.07160) analyze complex self-testing for bipartite correlations. [Shrotriya, Kwek and Bharti](https://arxiv.org/abs/2206.06092) study certification from temporal correlations, [Chen and Eisert](https://arxiv.org/abs/2305.19548) characterize sets of temporal correlations with extra assumptions, and [Sohbi et al.](https://arxiv.org/abs/2102.04608) use sequential projections to certify dimension. See [the search log](CONSENSUS.md) C365–372, C399–406. Polarization, equal-Gram isometries and spectral inversion with resolved gaps are standard. The claims for priority review are the specific three-test implication including (3), the complete scalar family under the visibility test, and the sharpness examples for stationary clocks.

The measurement law is a substantive assumption. For general instruments the probability of an outcome does not specify the state update and (3) can fail. Claims about all future records refer to these same fixed tests, no extra quantum operations and no intervening free evolution beyond what is built into the labels. The [error analysis](REPEAT.md) is for a finite-dimensional reference. The isometry and scalar conclusions in sections 1–2 have Lean proofs. The applications to spectra, examples, product limits and interpretation in sections 3–6 are written arguments, with the scalar algebra of (4) formalized in `Three.cost`.
