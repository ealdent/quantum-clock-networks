# Lower bounds even with a known spectrum and a unique ground

Consider certificates of the type in [RETURN-QUADRATIC](RETURN-QUADRATIC.md). The reference is given, settings can depend on it, and probabilities are known exactly. Count each probability separately. We allow the certifier **any** fixed binary outcome string followed by a yes to the return test. This includes the two strings used in the upper bound. The lower examples have strictly positive excitation energies, a unique ground preparation and the same energy multiset and projection rank in each comparison. Except for possible unused padding in a dimension budget, the reference and the rival are cyclic.

## 1. The linear obstruction

Let a real vector space of parameters $T$ have dimension $N$. Suppose a neighborhood of $T=0$ is physical. Suppose also that every ordered amplitude shorter than $m$ is constant in $T$, and every amplitude at $m$ is affine in $T$ with all the slopes together separating $T$. A signed string with no answers expands by replacing each complement with $I-P_t$. Only the term without deletions has length $m$, and its coefficient is $+1$ or $-1$. Therefore equality of the *complex* amplitudes of the tested full words suffices for equality of all the requested joint probabilities. It imposes at most two real linear constraints per word. In fact all strings at the same dates and order cost at most two constraints **together**.

Any list of $q$ words with $2q<N$ misses a nonzero direction. Scale it small enough to stay physical. The resulting clock agrees on every test in the list and differs at the target order somewhere. A fixed nonreal earlier amplitude rules out equivalence by conjugation. For depth two we give a separate reason. Adaptation to previous exact answers cannot remove the obstruction. Follow the transcript on the reference and apply the construction to the settings it actually selects.

A reference with terminal freedom in an *interior* matrix is important. Counting the parameters of an arbitrary family of projectors would not suffice for a reference-dependent lower bound. One probability at an extremum could otherwise impose many conditions.

## 2. Depth two

Take $U_t=e^{-itH}$ in dimension $d$. Let $H$ be diagonal with energies $0,1,\ldots,d-1$, let $g$ be the first basis vector, and project onto
$$
      \psi=\sqrt p\,g+\sqrt{1-p}\sum_{j=1}^{d-1}\sqrt{\lambda_j}\,e_j
$$
with $0<p<1$, all $\lambda_j>0$ and $\sum\lambda_j=1$. Start at uniform weights. The first amplitude is fixed. The second, in one choice of lag direction, is
$$
                 p^2+p(1-p)\sum_{j=1}^{d-1}\lambda_j e^{-ijt}.
$$
The real dimension is $d-2$. Distinct weights give distinct functions by Fourier independence. No such function is the conjugate of another since its nonconstant frequencies all have the same sign. Thus $\lceil(d-2)/2\rceil$ words can be necessary. Combined with the [linear upper bound](RETURN-QUADRATIC.md#5-counting-the-probabilities), this settles the growth at depth two.

## 3. A common prefix for higher orders

For $j\ge1$ use the following chain to reach an $(L+1)$-dimensional block $F$ after $j$ projections. Start with $g$, then $j-1$ two-dimensional blocks, then $F$. Give the two-dimensional blocks distinct positive energies within each block. In block $i$ write $a_i,b_i$ for the orthogonal normalized sum and difference of the energy axes. In $F$ use $L+1$ distinct positive energies and let $a_j$ be their normalized equal superposition. Set $b_0=g$ and include in the seed projection the orthogonal rays
$$
                     (b_{i-1}+a_i)/\sqrt2,\qquad i=1,\ldots,j .
$$
The rest of the seed acts on $K=F\ominus\mathbb C a_j$ and additional levels described below. No projection passes more than one block. Through $j$ questions the complex word states are independent of this extra part. They span all blocks through $F$. Indeed at each step $2Pb_{i-1}-b_{i-1}=a_i$, and translates of $a_i$ span its entire block by frequency independence. Translation of a word just translates all its dates. Thus the $K$ components of the length-$j$ words span $K$, since shorter words cannot reach it. Their projections to the last block, and all their lower components, are common to every choice of the extra part.

In particular the two-question amplitude from the first ray has strictly positive excited spectral weights and is nonreal for some lag, as is seen from its nonzero imaginary derivative at zero. This fixes the conjugation convention in every higher-order construction.

## 4. Odd depth $m=2k+1$

Use $j=k$. Add an $L$-dimensional copy of $K$. On $K$ plus this copy let the additional seed be the orthogonal projection
$$
      \begin{pmatrix} Z & R\\ R & I-Z\end{pmatrix},\qquad
      Z=\tfrac12 I+T,\qquad R=\sqrt{Z(I-Z)},\qquad T=T^*,\quad\|T\|<1/2.
$$
All these matrices commute as functions of $Z$, so squaring gives the same matrix. Give the copy any fixed positive energies. The complex dimension is $1+2(k-1)+(L+1)+L=m-1+2L$. The parameter space of Hermitian $L\times L$ matrices has real dimension $L^2$.

All amplitudes through $2k$ agree by splitting into halves. At length $2k+1$ translate the middle date to zero. The amplitude difference is exactly
$$
                                \langle v_a,Tv_b\rangle,                              \tag{1}
$$
where $v_a,v_b$ are the $K$ components of the two length-$k$ words (one reversed). They span $K$ independently. Hence (1) vanishes for every word exactly when $T=0$. The copy becomes cyclic because $R$ is invertible. This proves the odd lower bound $\lceil L^2/2\rceil$.

For $m=3$ there are no intermediate pairs. For example $d=22$ permits $L=10$ and at least 50 distinct words are necessary. This statement applies even to an experiment that can check **every** binary string at each selected word with a final yes to the return test.

## 5. Even depth $m=2k\ge4$

Use the same prefix with $j=k-1$. Instead of one new block add two $L$-dimensional copies at two distinct positive energies $\alpha,\beta$. Embed $K$ isometrically into them by
$$
                    W_T v=(\sqrt Z\,v,\sqrt{I-Z}\,v),\qquad Z=\tfrac12 I+T .
$$
The extra seed is the orthogonal projection onto the vectors $(v,W_Tv)/\sqrt2$ in $K$ plus the two copies, for $v\in K$. Its compression to $K$ is always $\tfrac12 I$. The dimension is $1+2(k-2)+(L+1)+2L=m-2+3L$. Both copies are cyclic, since their two energies are distinct and both square roots invertible.

Through depth $2k-2$ use the unchanged halves. At $2k-1$ only the unchanged compression is added. At depth $2k$ use two length-$k$ words. In each, translate its final date to zero to describe the output before translating it back. Only the two-copy component changes. It is $W_Tv/2$ with $v$ the preceding length-$(k-1)$ state's component in $K$. The difference of the two final dates is an arbitrary lag $s$ independent of both preceding prefixes. Now
$$
     W_T^*U_sW_T=e^{-i\alpha s}Z+e^{-i\beta s}(I-Z).
$$
Consequently the full amplitude changes by
$$
                  \tfrac14(e^{-i\alpha s}-e^{-i\beta s})\langle v_a,Tv_b\rangle,
$$
up to the choice of lag sign. This separates $T$ since the two phases can differ and the vectors span $K$. Again $\lceil L^2/2\rceil$ words can be necessary. This construction can hide the first difference in **translation on newly reached levels**, whereas the odd construction hides it in the action of the question at a fixed time.

## 6. Scope

The constructions are private mathematical examples. They do not establish a lower bound for coherent controls, arbitrary initial states, arbitrary final effects, or sums of outcomes from a different experiment. They are consistent with the general use of linear constraints in [quantum tomography with prior information](https://arxiv.org/abs/1109.5478). Projection dilation and the spectral theorem are established tools. The proposed step here is a specific delayed pair of constructions preserving every shorter amplitude and putting many independent real directions into the first observable difference.


## 7. Checks

[`ModularTime.ReturnSteps.indistinguishable`](ModularTime/StepLower.lean) checks the small invisible perturbation for any family of separating real-linear complex functionals on a real normed parameter space. The physical constructions above are mathematical proofs. [The numerical test](verification/quadratic.py) builds the actual projections, solves the null-space problem for seven prechosen words at each of depths three to six with $L=4$, and checks all binary strings there. On 160 fresh words at each depth it compares the perturbed amplitudes with the predicted linear changes. The largest observed amplitude gaps were about $0.0624,0.0341,0.0120,0.00459$ respectively. The script uses fixed pseudorandom inputs and floating-point arithmetic.

