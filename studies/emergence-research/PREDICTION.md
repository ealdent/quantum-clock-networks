# Either the entire future is fixed, or the very next test can expose ambiguity

Take the exact probabilities of **all strings of at most $n$ binary questions**, $n\ge1$, on a translated family, with a unique ground preparation. Does uncertainty first become visible only after another hundred interventions? For two particular proposed devices, it might. Over all physical devices compatible with the data there is a stronger conclusion.

**Candidate theorem.** If the data allow any ambiguity in any longer record, they allow two devices which agree through depth $n$ and disagree at depth **$n+1$**. One can prescribe **any nonzero lag modulo a period** from the last question to the extra test. The devices may depend on that choice. There is even a single scalar test of whether any ambiguity remains, using completions of the truncated Gram matrix. No dimension, spectral gap or upper energy cutoff is assumed.

This is a result about point identification from exact distributions. It does not make a missing physical experiment identifiable by measuring one extra bit in one trial, or bound the number of trials needed. It uses the full set of translated labels. See [the sharp comparison for devices sharing more amplitude data](BOUNDARY.md).

## 1. Setting and result

Take a nontrivial time group $G=\mathbb R$ or $\mathbb R/T\mathbb Z$, with all its labels available, and one orbit $P_s=U_s P U_s^*$ of orthogonal projections. Here $U_s=\exp(-isH)$ is strongly continuous, $H\ge0$, and $\ker H=\mathbb Cg$ with $\|g\|=1$. In the periodic case use representations with $U_T=I$. If only the tested orbit is periodic, this is automatic on its reachable space, since $U_T$ fixes every word applied to $g$. We assume no smaller period is imposed as a side condition. Measurements may be chosen in arbitrary order. A sign specifies $P_s$ or $I-P_s$. Write $v_w=Wg$ for the unnormalized vector of an outcome history $w$, with the latest test at the left. Its occurrence probability is $p_w=\|v_w\|^2$. A new result at setting $s$ is written $(s,\pm)w$.

Fix a physically consistent table $p$ through depth $n$. All conclusions are relative to this model class, with common translations. Undated labels whose metric and symmetries force the translations by [the intrinsic theorem](INTRINSIC.md) fit after one calibration. An arbitrary origin and unit may be fixed. Reversing the parameter together with complex conjugation preserves positive energy. If some labels cannot be distinguished by the records, the assertion applies to an agreed translation law or quotient, with no untracked change in that law between devices.

Define $V_j$ as the closed span of the $v_w$ through depth $j$. Write
$$
       \ell(w)=\operatorname{dist}(v_w,V_{n-1})^2,\qquad |w|=n.             \tag{1}
$$
This quantity can depend on the completion. For any fixed nonzero $\tau\in G$, the following are equivalent.

1. All future ordered record probabilities are fixed. Equivalently in this model, the full reachable dynamics and questions are fixed up to a common unitary identifying the input and labels.
2. For every prefix $w$ of length $n$ ending at setting $s$, the joint probability of $w$ followed by **yes at $s+\tau$** is fixed.
3. Every admissible depth-$n$ Gram matrix is **flat**. This means $V_n=V_{n-1}$, or $\ell(w)=0$ for all $w$ in every completion.
4. There is exactly one admissible Gram matrix through depth $n$.
5. The real number in section 5 has the same value for every admissible Gram matrix.

The word **every** in 3 matters. One flat realization is not by itself a uniqueness certificate. Even the one-test probability $0<p<1$ of a ground clock leaves excited energies free. An example with both flat and nonflat completions at the same depth is given by the [two-test effect analysis](PAIRS.md).

An additional equivalent condition is that for each fixed $w$, the probability of getting the opposite of its last answer in a near-immediate repetition tends uniformly to zero **over compatible devices**, as the lag tends to zero. For this last criterion the absence of an externally fixed upper energy bound matters.

## 2. Admissibility is a condition on a kernel

Index $K$ by all words including the empty word through depth $n$. The convention is $K(u,v)=\langle v_u,v_v\rangle$ linear in the second slot. A shift $t w$ adds $t$ to every setting. Require the following.

* $K$ is Hermitian and positive semidefinite on each finite subset, $K(w,w)=p_w$ and $K(\varnothing,\varnothing)=1$.
* In the corresponding Gram vectors, $v_{(s,+)u}+v_{(s,-)u}=v_u$ for $|u|<n$. The yes and no extensions at the **same** setting are mutually orthogonal, even on different shorter histories. These conditions use only the kernel, by testing the vector equation against all columns.
* $K(tu,tv)=K(u,v)$. For every $w$, the scalar $K(w,t w)$ is the Fourier transform with sign $-itE$ of a finite positive measure on $[0,\infty)$, with atom at zero equal to $|K(\varnothing,w)|^2$. For a period the energies are nonnegative integer multiples of $2\pi/T$.

These conditions are **necessary and sufficient**. Work in the Hilbert space completion of the formal span modulo zero norm. The shifts permute the vectors isometrically and extend to a unitary group. The diagonal Fourier condition gives continuity on each generator by the squared difference formula and hence strong continuity everywhere. By the spectral theorem and uniqueness of Fourier transforms, negative spectral projections annihilate every generator. The zero spectral projection of each generator has the squared norm already accounted for by its component along $g=v_\varnothing$. Thus the ground space is exactly $\mathbb Cg$.

For each $s$ let $\widehat P_s$ project onto the closed span of the yes extensions at $s$ of words of length less than $n$. Orthogonality and additivity imply
$$
                   \widehat P_s v_u=v_{(s,+)u}\qquad (|u|<n).
$$
The shift maps these spans onto one another. The resulting genuine orbit realizes the full kernel, including all its individual probabilities. No commutation between different settings was used. For the real line this is generally an infinite kernel problem with a spectral condition, not a finite semidefinite program.

For the same probability table **all** $K(\varnothing,w)$ are fixed, by [the recovery of ordered amplitudes at fixed depth](RECORDS.md#2-from-real-probabilities-to-complex-products). This is where the one-sided spectrum, unique vacuum and complete translates enter. The zero-atom condition becomes linear once these numbers are fixed. In particular convex mixtures of admissible kernels are admissible. An unrestricted direct sum of two ground devices would have two ground vectors. The truncated cyclic span just constructed avoids that problem.

Flatness can be tested without assigning a dimension. For each $w$, (1) is the infimum of the squared norm of $v_w-\sum c_j v_{u_j}$ over every finite list of shorter words and complex coefficients. Each such squared norm is linear in $K$. A candidate lower bound on $\ell(w)$ is equivalent to the same lower bound for every one of these expressions. Equivalently use positive semidefiniteness of each finite Gram block with that bound subtracted from the $w,w$ entry. The supremum over feasible $K$ need not be attained. Strict positivity of **any** feasible value is enough.

## 3. Why a new direction can be read one test later

Take any admissible realization with $\ell(w)>0$. Use its truncated realization from section 2 and write $V=V_{n-1}$, $D=V_n\ominus V$, so $V_n=V\oplus D$. Both summands reduce the unitary group. Split the prefix vector into $x+y$, $x\in V,y\in D$, $\|y\|^2=\ell(w)$.

Let $R_t$ be any auxiliary unitary group with strictly positive spectral support on a space $L$, with unit vector $\xi$ and characteristic function $\phi(t)=\langle\xi,R_t\xi\rangle$. No invariant vector is permitted. In the periodic case $R_T=I$. Define
$$
 \begin{aligned}
 \mathcal H'&=V\oplus(D\otimes L),&
 U'_t&=U_t|_V\oplus(I_D\otimes R_t),\\
 J(x+y)&=x+y\otimes\xi,& J_s&=U'_s J U_{-s}.
 \end{aligned}
$$
The ground is still simple and positive energy is preserved. $J_s$ fixes $V$ and sends $D$ onto $D\otimes\mathbb C R_s\xi$. Define two projective devices, $b=0,1$, by
$$
 P_s^{(b)}=J_s\widehat P_s J_s^*+b(I-J_s J_s^*).                  \tag{2}
$$
These are translates of the two seeds by the **same** $U'$. On $V$ they act by $J_s\widehat P_s$. The complementary outcomes also have the transported action. By induction all histories below depth $n$ have exactly their old vectors. A history of depth $n$ with latest label $s$ has vector $J_s v_w$ for either device. All the supplied probabilities are unchanged. Even all original complex words through degree $2n-1$ are preserved because one of the two shorter vectors in their inner product is in $V$. The two new devices share complex products with **each other** through $2n$.

At the next setting $s+\tau$ the first term in (2) is common, and the second differs by the orthogonal complement of the new sheet. Hence the joint last-yes gap is exactly
$$
             \boxed{\quad \ell(w)\,[1-|\phi(\tau)|^2].\quad}     \tag{3}
$$
This holds for **every** prefix with the same choice of the two devices, also for an adaptively selected prefix. For a prefix with $p_w>0$ divide by $p_w$ for the conditional gap. There is no claim about outcomes conditioned on a zero-probability branch.

For any prescribed nonzero lag one may achieve $\phi(\tau)=0$. On the line choose equal weights at two positive energies spaced by $\pi/|\tau|$. On a circle take positive integer harmonics. For a rational fraction of a cycle use a uniform distribution on one full set of roots of unity. For an irrational fraction, positive multiples are dense on the unit circle, so three phases can be chosen close enough to an equilateral triangle to contain the origin strictly. Use its barycentric weights. For any **finite** set of nonzero lags convolve the corresponding frequency laws. The characteristic functions multiply, so a single pair attains the full gap at every selected lag. These constructions can use finite auxiliary dimension for each such finite set.

Uniformly over $|t|\ge a>0$ on the line a uniform energy density on $[b,b+W]$, $b>0$, gives $|\phi(t)|\le2/(Wa)$. On a circle the first $N$ positive harmonics give $|\phi(t)|\le1/(N|\sin(\pi t/T)|)$ away from complete laps. Thus a single pair can make the gap near $\ell(w)$ uniformly outside any neighborhood of a repeat. At zero lag both devices respect exact projective repeatability. By choosing lags tending to zero and adjusting the auxiliary frequencies one sees that any nonflat completion excludes uniform continuity of the last-answer repeat probability across the class. At least one of the devices must have opposite-answer probability at least $\ell(w)$ at that lag, since the two nonnegative joint probabilities differ by that amount. With a unique prediction, continuity for any one device proves the converse.

## 4. Why universal flatness settles *every* later prediction

Let $A,B$ be any compatible devices. For each word of length at most $n$ form
$$
             z_w=(v^A_w,v^B_w)/\sqrt2,\qquad g_-=(g_A,-g_B)/\sqrt2.
$$
Their joint Gram matrix is the average of the two admissible matrices. It is admissible by section 2, and $g_-$ is orthogonal to the whole truncated span by equality of all amplitudes through order $n$. If every admissible matrix is flat, this joint span is already the closed span at $n-1$. It is invariant under the paired projections, which send shorter words into the span at $n$. Consequently it contains the paired vectors of **all** lengths. Orthogonality to $g_-$ proves equality of all complex amplitudes. This fixes the full Gram space and all ordered probabilities, and the unitary matching words also matches translations and questions on the reachable spaces.

This argument proves $3\Rightarrow1$. Clearly $1\Rightarrow2$, and (3) proves $2\Rightarrow3$. By the all-depth amplitude theorem, 1 implies 4. The proof does not claim a given pair of different extensions already disagrees at the next step. It constructs a pair that does, as long as the data leave any freedom.

## 5. One scalar suffices inside the completion problem

Fix a countable dense list $w_j$ of length-$n$ words, including all sign patterns and using a dense countable set of labels. Fix $a_j>0$ summing to one, for instance $2^{-j}$ starting at one. Use
$$
                 C_\tau(K)=\sum_{j\ge1} a_j
                     \operatorname{Re} K(w_j,\tau w_j).           \tag{4}
$$
This is an absolutely convergent linear functional. It is a mathematical probe of the unknown completion, not an additional experimental outcome. Constancy of this single scalar means its supremum and infimum over admissible matrices are equal.

For any one nonflat completion, replace its last subspace as in (2), taking a **single** auxiliary frequency $\omega>0$. Both choices of $b$ then coincide. The squared masses $\ell(w_j)$ are unchanged. For the new matrix,
$$
 \operatorname{Re}K_\omega(w_j,\tau w_j)
     =\operatorname{Re}\langle x_j,U_\tau x_j\rangle
         +\ell(w_j)\cos(\omega\tau),\qquad x_j=\operatorname{proj}_V v_{w_j}.
$$
Some $\ell(w_j)>0$ since the word vectors are continuous and the list is dense. Two positive frequencies with distinct cosines therefore change (4). On the line one can choose $+1,-1$ for the cosines. On a circle at a nonzero lag the positive integer harmonics cannot have constant cosine. This proves $5\Rightarrow3$ and $4\Rightarrow5$ is immediate. In particular on the line the width of (4) is at least twice $\sup_K\sum_j a_j\ell_K(w_j)$. The observable from the next-test experiment is (3). One does not measure (4) as a substitute for the unknown kernels.

## 6. How large can the guaranteed disagreement be?

Equation (2) permits the simultaneous choice of the yes-favoring extension for every history. With orthogonal auxiliary flags at the chosen lag the two final-bit probabilities, averaged over prefixes of any one protocol, differ by exactly $\sum_w\ell(w)$. This sum is at most $2^{-n}$ by [the boundary estimate](BOUNDARY.md#2-proof-of-the-transcript-bound). The probabilities of specific prefixes may be tiny. For joint probabilities the bound $4^{-n}$ per prefix cannot be improved without more assumptions. [The real equally spaced examples](BOUNDARY.md#3-a-family-that-attains-the-bound) attain both bounds with the same rank, spectral list and cyclic dimension.

These bounds apply to devices that share the matched amplitudes through order $2n$. Equation (3) constructs such a pair. They are **lower witnesses** for the ambiguity of the original probability table. Other compatible devices with different lower amplitudes beyond order $n$ can be further apart. The criterion is exact at zero ambiguity.

If the allowed excited energies contain two bands or values with different phases at the selected lag and the replacement does not violate another restriction, a nonzero gap is still possible by assigning positive weight to each. Under a fixed upper cutoff the near-zero uniform continuity criterion no longer works. For instance, $\|U_t-I\|\le |t|\|H\|$ when the generator is bounded. The constructions also need not preserve an externally given dimension, rank, Hamiltonian, tensor factorization or locality constraint. They concern an observer who has **not** fixed these features in advance.

## 7. Earlier work

The construction of projectors on a truncated space of histories is established. Budroni, Moroder, Kleinmann and Gühne prove sufficiency of a positive moment matrix with projective consistency constraints for temporal correlations and use the span of outcome extensions to realize the measurements. See [Bounding Temporal Quantum Correlations](https://arxiv.org/pdf/1302.6223#page=3) and [its appendix](https://arxiv.org/pdf/1302.6223#page=7). The related use of rank stabilization to extract representations in noncommutative polynomial optimization is also established. See [Pironio, Navascués and Acín, Theorem 2](https://arxiv.org/pdf/0903.4368#page=12). These techniques are inputs.

Here the extra conditions require that all labels belong to the same translated family with a specified one-sided energy law and simple invariant state. The proposed contribution is the **equivalence** between universal prediction, flatness of every compatible matrix and one-step determination at any prescribed nonperiod lag, with the quantitative construction (3) and the single functional (4). The question is different from finite Markov order. It asks which other devices have the same truncated law, not how much of a past one must keep to predict a particular process.

