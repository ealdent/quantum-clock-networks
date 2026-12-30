# Finite dates, missing energy bounds and the ground-state question

Suppose repeated experiments make a **finite table of exact probabilities** available. A finite menu of settings and a finite maximum history length suffice. The state is a stationary unit vector $g$, the questions are translates of one binary projection, and the update on each branch is projective. In the rotating frame, between two questions separated by a lag $t$ apply $U_t=e^{itH}$ and use the same seed $P$ at every step. The preparation has relative energy zero. Allow negative lags if the intervention labels can be queried out of order. Positive lags suffice for the example in section 2.

There are three different answers to whether the prepared state can be at a **simple ground**.

1. **Grid.** At a common spacing $\Delta$, no table from this stationary model can exclude a unique ground if the energy budget allows $2\pi/\Delta$. The exact feasibility problem is a finite positive semidefinite matrix problem. Section 4 gives an additional test under a smaller energy ceiling.
2. **Arbitrary finite list.** At three suitably chosen dates there are exact two-test data excluding even a **degenerate** ground. But every stationary table is a limit of finite simple-ground tables. Thus no strictly positive noise tolerance can separate the energy signs at finitely many preset dates under the unrestricted model.
3. **Random lags.** A fixed continuous distribution on a bounded interval changes the answer. A [linear score](TWO-SIDED.md) separates a particular stationary source from **all** ground sources by at least $11/108$. It needs three types of two-test experiment.

The distinction between the second and third answers is the order of quantifiers. The competitor in the randomized experiment is fixed **before** fresh delays are drawn. One cannot fit a new high-frequency device after seeing the realized dates and still apply the same statistical test to it.

## 1. Why a grid erases energy sign

Suppose every used lag is in $\Delta\mathbb Z$ with $\Delta>0$. The only evolution entering the trials is $S=U_\Delta$ and its powers. On $g^\perp$, choose the argument of every eigenvalue in $(0,2\pi]$, assigning $2\pi$ even at eigenvalue one. In infinite dimension use the bounded Borel functional calculus. Divide by $\Delta$ to define a new Hamiltonian on that space, and give $g$ energy zero. Then $\ker H'=\mathbb Cg$, $0\le H'\le2\pi/\Delta$ and $e^{i\Delta H'}=S$. Thus the entire grid action is preserved, including all complex products of arbitrary finite length. A gap above zero is not required. With a finite number of dimensions there is a gap.

The endpoint $2\pi/\Delta$ is sometimes necessary with a unique ground. If $0<p=\|Pg\|^2<1$ and two tests a step apart never disagree, then $U_\Delta Pg=Pg$ by the mismatch formula in [TWO-SIDED](TWO-SIDED.md#3-pair-probabilities-and-a-frequency-filter). The nonzero centered vector $Pg-pg$ needs positive multiples of $2\pi/\Delta$ in any simple-ground realization. Two levels suffice for equality.

This also gives a useful warning about calibration. A scheme based on a finite table at a fixed resolution cannot guarantee rejection of every ground explanation without information on the accessible energies. Fine grids increase the required energies and leave the obstruction intact.

## 2. Three dates are enough for exact exclusion, with zero robustness

Use the model in [TWO-SIDED, equation (3)](TWO-SIDED.md#2-model-and-conclusions) with $\omega=1$. Use just the dates
$$
                              0,\quad 1,\quad \pi/2.
$$
For every pair take the earlier question first. Write $p=1/2$, $v=Pg$, and $x_t=U_t(v-pg)$. The real Gram matrix of the centered vectors is given by $\operatorname{Re}\langle x_s,x_t\rangle=p-p^2-d(t-s)/2=\cos(t-s)/4$. In particular its zero directions force the **vector** identity
$$
                         x_1=\cos(1)x_0+\sin(1)x_{\pi/2}.           \tag{1}
$$
It holds in every exact competing model. Apply the spectral theorem to the squared residual. At almost every energy of $x_0$,
$$
                     e^{iE}=\cos(1)+\sin(1)e^{iE\pi/2}.
$$
Taking absolute squares gives $\cos(E\pi/2)=0$ since both coefficients are nonzero. So $E$ is an odd integer. The right hand side is then $e^{\pm i}$. By irrationality of $\pi$ the only possibilities are $E=1,-1$. In a ground realization only $+1$ survives. This forces $\langle v,U_{\pi/2}v\rangle=(1+i)/4$. By Cauchy–Schwarz the probability of two yes outcomes must be at least $|(1+i)/4|^2/p=1/4$, whereas the actual value is $1/8$. The contradiction also holds for an upper spectral endpoint by conjugation.

Two dates always lie on a common grid. A single measurement gives only $p$. Thus three dates and depth two are both necessary in the indicated sense. At those same three dates take $-1$ to $4k-1$ along an unbounded sequence with $e^{4ik}\to1$. The two nonzero-date unitaries approach the target, exactly at $\pi/2$. This is a simple-ground approximation on the **same three-dimensional space**.

The conclusion is compatible with [the reversal result for pure reading states](REVERSE.md). There one can shift all energies by a common amount without changing the observations. Here the zero of energy is fixed **relative to the prepared state**, and the same projection connects it to all the observed frequencies.

## 3. Exact finite characterization on a grid

Form a finite tree of requested histories. Include all predecessors and both outcomes of every requested edge, filling unmeasured probabilities by unknowns. Use separate trial trees if needed, identifying their initial vectors. Put a formal vector $v_u$ at each node and $v_\emptyset=g$. These vectors are expressed in the frame immediately after the last question. No normalization is done after conditioning. For a transition at integer lag $k$ from node $u$ introduce its arriving vector $z$ and two outgoing vectors $v_+,v_-$. Introduce $|k|-1$ intermediate vectors if $|k|>1$.

Make a list of ordered pairs $(x_i,y_i)$ to which **one unitary step** should send the first vector to the second. Include $(g,g)$. For a positive lag use the forward chain $v_u\to\cdots\to z$ and for a negative one use the reverse chain $z\to\cdots\to v_u$. At lag zero identify $z=v_u$. All vectors are accounted for by one Hermitian matrix $G$ of unknown inner products. Impose exactly the following constraints.

* $G\succeq0$, $G_{gg}=1$, and $G_{uu}$ is the required **joint** probability for each supplied history. Impose any specified linear relations between these probabilities as well.
* $z=v_++v_-$ in every transition. Set the squared norm of the indicated residual to zero. Every yes child is orthogonal to every no child over **all** transitions.
* $\langle x_i,x_j\rangle=\langle y_i,y_j\rangle$ for every pair in the step list.

All these constraints are linear in the entries of $G$ apart from positivity. They constitute an exact feasibility test. Real parts alone suffice if the input constraints are real probabilities. To infer a range, minimize and maximize the unknown joint probability over this same set. The feasible set is compact, since the diagonal entries are at most one by induction along each chain, and positivity then bounds every entry.

**Proof.** Necessity follows by following the actual unnormalized branches. Conversely factor a feasible matrix into vectors on a space of dimension $\operatorname{rank}G$. Equal Gram matrices give a well-defined isometry $S_0:x_i\mapsto y_i$ on the span of the sources. In finite dimension extend it to a unitary $S$ on the same space by matching orthonormal bases of the two complements. The projection onto the span of all yes children sends every arriving vector to its prescribed yes child, with the other child as complement. Induction realizes every specified branch. Section 1 realizes $S$ by a Hamiltonian with unique ground. The least possible **complex** dimension is therefore the minimum feasible complex Gram rank. Rank minimization can be hard, and taking real parts can increase the rank. Ordinary feasibility does not require doing so.

If a period of $q$ grid steps is required, include the full cycle of $q$ step pairs at every necessary source and require the last to return to the first. Then $S^q$ fixes the spanned space and the continuous clock obtained by the same logarithm has that period. This need not be its least period.

## 4. A smaller bandwidth and a test for an unavoidable second ground vector

Suppose $0<\theta=\Omega\Delta<2\pi$ and we require $0\le H\le\Omega$. For each candidate Gram matrix form the operators from section 3, with $D=\operatorname{span}\{x_i\}$ and $S_0:D\to\mathcal H$. Set $\alpha=\theta/2$. On $D$ form the quadratic form
$$
          Q(x)=\operatorname{Re}\langle x,e^{-i\alpha}S_0 x\rangle-
                                  \cos(\alpha)\|x\|^2 .              \tag{2}
$$
When the ground may be degenerate add just $Q\succeq0$ to section 3. It is a linear matrix inequality in the original Gram entries by using the $x_i$ as a generating list. Complex entries now matter. For a **unique** ground add the extra check
$$
           \boxed{\qquad (S_0-e^{i\theta}I)\ker Q=\mathbb C g .\qquad}     \tag{3}
$$
Here $I$ on $D$ denotes inclusion. This is a subspace test on a given Gram solution. Equivalently check rank one of the Gram matrix of these images restricted to the null space of the form on coefficients. The image contains $g$ up to a nonzero scalar. This last condition is **not asserted to be a linear matrix inequality** over unknown Gram entries.

More generally,
$$
                \dim (S_0-e^{i\theta}I)\ker Q
$$
is the least possible multiplicity of the lower endpoint for extensions of this Gram solution. No increase of the ambient dimension can lower it. The minimum can be realized without enlarging the space at all. If $\Omega=0$, simply require that every step pair consist of equal vectors, with total dimension one for simple ground.

### Proof

The arc of allowed step eigenvalues is $e^{iu}$, $0\le u\le\theta$. On the arc, $\cos(u-\alpha)-\cos\alpha$ is nonnegative and vanishes only at the endpoints. Thus $Q$ is positive semidefinite. In **every** dilation or extension, a vector in its kernel can have spectral weight only at the endpoints. Subtracting $e^{i\theta}x$ from its image isolates the lower endpoint component. This proves the lower bound and the necessity of (3).

To attain that bound, let $T=e^{-i\alpha}S_0$, $c_0=\tan(\alpha/2)>0$. The map $I+T$ is injective on $D$ since $\cos\alpha>-1$. On $M=(I+T)D$ define
$$
                 B(I+T)x=-i(T-I)x/c_0 .
$$
This is a symmetric contraction into the ambient space. Symmetry follows by expanding inner products and cancelling $\langle Tx,Ty\rangle=\langle x,y\rangle$. The squared-norm inequality is precisely
$$
        2\|x\|^2-2\operatorname{Re}\langle x,Tx\rangle
        \le c_0^2(2\|x\|^2+2\operatorname{Re}\langle x,Tx\rangle),
$$
equivalent to (2) by the half-angle identity. Equality corresponds to $x\in\ker Q$.

Here are the details of a finite-dimensional extremal extension. Put $J:M\hookrightarrow\mathcal H$, $L=J-B$, $A=J^*L$. Then $A\ge0$ and $L^*L\le2A$. The latter follows by subtracting $B^*B$ from the identity on $M$. Use the Moore–Penrose inverse and set
$$
             Y=L(A^\dagger)^{1/2},\qquad C=I-YY^*.
$$
Since $\ker A\subseteq\ker L$ and $L^*J=A$, we have $YY^*J=L$ and $\|Y\|^2\le2$. Thus $C$ is a self-adjoint contraction extending $B$. Its negative endpoint space is precisely
$$
                \ker(I+C)=\{L u:u\in M,\ \|Bu\|=\|u\|\}.            \tag{4}
$$
Indeed a negative endpoint vector belongs to the range of $YY^*$ and hence is $Lu$ for some $u$. Since $Lu=(I-C)Ju$, the condition is $(I-C^2)Ju=0$, equivalent by positivity to the norm identity.

Undo the Cayley transform,
$$
           S=e^{i\alpha}(I+i c_0 C)(I-i c_0 C)^{-1}.
$$
It extends $S_0$, as can be checked by applying both factors to $(I+T)x$. The eigenvalues lie on the required arc. Its eigenvalue one comes only from $C=-1$. Direct substitution gives
$$
        L(I+T)x=(1+i/c_0)e^{-i\alpha}(S_0-e^{i\theta}I)x.
$$
Together with (4) this proves (3) and the exact multiplicity formula. The unique logarithm taking values in $[0,\Omega]$ on the prescribed arc gives the continuous-time Hamiltonian. For example, a second vector constrained by the data to repeat perfectly after one step is an obstruction when (3) is imposed, even if the relaxed feasibility test passes.

## 5. Arbitrary finite designs admit finite models

Allow any finite set of real lags, with their exact relations. There is a useful matrix-measure version of section 3. Keep the node vectors, arriving vectors and the same projection constraints. Write $N$ for the number of formal vectors including $g$. Specify $G(t)_{ij}=\langle v_i,U_t v_j\rangle$ at zero and the finitely many required lags $t$. Require
$$
                   G(t)=\int e^{itE}\,dM(E),                       \tag{5}
$$
where $M$ is a positive $N$-by-$N$ matrix measure. The row and column of the prepared vector must be supported at zero. If the ground is simple require support on $[0,\infty)$ and rank one of $M(\{0\})$. For a degenerate ground drop just this rank requirement. For an arbitrary stationary vector allow any real energies and allow other mass at zero. Other prescribed measurable spectral sets can be imposed directly.

Use $G(0)$ for the usual Gram constraints and express $z=U_t v_u$ by
$$
             G(0)_{zz}+G(0)_{uu}-2\operatorname{Re}G(t)_{zu}=0 .
$$
Then (5) and these constraints are necessary and sufficient. There is a finite-dimensional realization, of dimension at most
$$
                     N^2(1+2r)+N ,
$$
where $r$ counts distinct positive absolute lags. This bound is for existence and can be very loose.

**Proof.** The spectral projections of any realization give $M$. Conversely first keep its entire atom at zero, using at most $N$ orthogonal dimensions. For the rest use the trace measure. Its matrix density is positive with trace one almost everywhere. Write it as the sum of the outer products of the columns of its positive square root, using a finite auxiliary column index. Include the real coordinates of these Hermitian rank-one matrices, and their products by the cosine and sine at each required lag, as functions to be integrated. These $N^2(1+2r)$ real functions are integrable. [Bayer and Teichmann, Corollary 2](https://arxiv.org/pdf/math/0502473#page=3) gives a finite positive combination of at most that many values **on the permitted nonzero support**. The zero-measure case is empty.

Take one basis vector per retained weighted rank-one term, with its energy, and construct the formal vectors using these coordinates and a Gram factor of the original zero atom. This realizes (5) on the finite list. Translate the resulting vectors by the diagonal Hamiltonian and use the projection construction in section 3. This proves exact finite compression. In particular using a limit point outside the allowed energy set is unnecessary.

## 6. No robust distinction on any finite list without an energy budget

Take that finite stationary realization. For the required lags $t_1,\ldots,t_r$ choose $b_k\to\infty$ with $e^{ib_k t_\ell}\to1$ simultaneously. This follows by compactness of the finite torus. Choose a convergent subsequence of the positive integer powers of the phase tuple, and take differences of far separated terms. Replace $H$ by $H+b_k(I-|g\rangle\langle g|)$. For large $k$ this is strictly positive off the prepared vector, which is unchanged. The same dimensions and projections suffice. At every required lag the operator norm error tends to zero. Products of contractions have a telescoping bound by the sum of the individual errors. All the recorded probabilities, and even any finitely many specified complex word comparisons, converge. For additional word comparisons include the necessary branch vectors in the compression.

On an infinite countable menu of preset times the same conclusion holds for bounded-length probabilities **averaged against any fixed discrete probability law**, by keeping a finite set of arbitrarily high probability. The same proof handles bounded rewards with a vanishing neglected tail. In particular sampling a random delay from a digital list alone has no distribution-free protection against high-energy alternatives. This is why the continuity of the lag law matters in [the contrasting experiment](TWO-SIDED.md#7-a-finite-trial-test).

## 7. Comparisons and checks

The use of a positive matrix on truncated histories follows [Budroni and collaborators](https://arxiv.org/pdf/1302.6223#page=7). The additional shift and common-projector constraints matter here. [Zhang and Sarovar](https://arxiv.org/pdf/1401.5780#page=6) already address sampling frequency in Hamiltonian identification. Classical support restrictions and extensions are also well studied. Compare [Zagorodnyuk on matrix trigonometric moments](https://arxiv.org/abs/1012.1534), his [open-gap problem](https://arxiv.org/abs/1403.5592), and [Yang and Xie on interval-restricted scalar frequencies](https://arxiv.org/abs/1605.02431). The Cayley transformation, extension of a symmetric contraction and rank-one moment reduction are standard methods. We supplied the finite algebra because the **unavoidable endpoint multiplicity in the actual step data** is important here. The candidate results concern its use for a simple ground, the joint experiments, and the contrast between exact finite exclusion and robust separation by randomized delays. A more general earlier statement in operator extension theory could subsume part of this calculation.

[Reproduction](verification/sampling.py) reduces a simulated 80-dimensional experiment to its 37-dimensional Gram span, constructs a new bounded generator there and replays all 30 nonempty branches. It checks 204 partial step maps on four arcs, including an endpoint forced only by a superposition and cases where a degenerate input admits a simple-ground reconstruction. It also checks the three-date obstruction, a high-frequency approximation, and an exact common-grid alias. These are numerical checks of the analytic proofs.

