# How much can one qubit say about a clock reading?

A source picks a label, such as an arrival position, with probability $p_i>0$. It prepares a two-level quantum system in state $\rho_i$. The labels can be numerous, the probabilities uneven, the signals noisy. How much information could they carry?

**A single average gives a sharp ceiling.** Draw two labels independently from the source. Include the chance of drawing the same one twice. Average the ordinary fidelity

$$
 F_{ij}=\|\sqrt{\rho_i}\sqrt{\rho_j}\|_1^2,\qquad
 f=\sum_{ij} p_i p_j F_{ij}.
$$

The [general signal problem](MIXED.md) uses the **square root** of this fidelity. For pure states $F_{ij}$ is the squared magnitude of the overlap. A high $f$ means typical signals are hard to tell apart.

For any finite qubit ensemble $1/2\le f\le 1$. Its Holevo information, in nats, satisfies

$$
 \chi=S(\bar\rho)-\sum_i p_i S(\rho_i)
 \ \le\ h_2\left(\frac{1-\sqrt{2f-1}}2\right),
 \qquad \bar\rho=\sum_i p_i\rho_i.
$$

Here $S$ is von Neumann entropy and $h_2(x)=-x\log x-(1-x)\log(1-x)$. This bounds information available from measurement. A single measurement need not extract all of it.

* **Optimal for each average.** Take two equally likely pure states with squared overlap $2f-1$. They have precisely the prescribed average and attain the ceiling.
* **All equality cases.** Every all-pure ensemble attains the formula for its own $f$. The only other possibility is that every signal is identical, giving zero information. Zero-probability labels can be left out.
* **Example.** At $f=5/8$ the ceiling is $h_2(1/4)$, about 0.8113 bits. Orthogonal signals with equal priors achieve one bit at $f=1/2$. A fully mixed state sent under every label has $f=1$ and carries zero bits.

[Range](../../explainer/index.html#proof/PathQubit.mean_range) · [Sharp upper bound](../../explainer/index.html#proof/PathQubit.entropy_bound) · [Attainment](../../explainer/index.html#proof/PathQubit.attain) · [If and only if](../../explainer/index.html#proof/PathQubit.sharp_iff).

## How the noise enters

A qubit density matrix has two nonnegative eigenvalues summing to one. Their product is its determinant. Set

$$
 w_i=2\sqrt{\det\rho_i},\quad w=\sum_i p_i w_i,\quad
 g(s)=h_2\left(\frac{1-\sqrt{1-s}}2\right).
$$

Then $0\le w_i\le1$ and $S(\rho_i)=g(w_i^2)$. A pure state has $w_i=0$. For qubits $F_{ij}=\mathrm{Tr}(\rho_i\rho_j)+w_i w_j/2$. This follows by squaring the trace of the positive square root in the fidelity and using the sum and product of its two eigenvalues. Summing gives an exact identity

$$
 4\det\bar\rho=2(1-f)+w^2.
$$

The right side lies in $[0,1]$. In particular $f\ge1/2$. Let $a=2(1-f)$. Two different curvature properties now give

$$
 S(\bar\rho)=g(a+w^2)\ \le\ g(a)+g(w^2)
 \ \le\ g(a)+\sum_i p_i g(w_i^2).
$$

The first step uses strict concavity of $g$ and $g(0)=0$. Split the chord from zero to $a+w^2$ in the proportions $a$ and $w^2$. Equality requires $a=0$ or $w=0$. The second step uses convexity of $x\mapsto g(x^2)$. Subtracting the average entropy gives the result. If $w=0$, every determinant vanishes. If $a=0$, every pair has fidelity one. The states then coincide.

[Two eigenvalues](../../explainer/index.html#proof/PathQubit.state_entropy) · [Fidelity identity](../../explainer/index.html#proof/PathQubit.square_fidelity) · [Averaging](../../explainer/index.html#proof/PathQubit.spread) · [Strict concavity](../../explainer/index.html#proof/PathQubit.ent_concave) · [Convexity](../../explainer/index.html#proof/PathQubit.curve_convex) · [Strictness](../../explainer/index.html#proof/PathQubit.strict) · [Identical states](../../explainer/index.html#proof/PathQubit.identical).

## What came before

[Miszczak, Puchała, Horodecki, Uhlmann and Życzkowski](https://arxiv.org/pdf/0805.2037#page=5) give the qubit fidelity identity and credit Hübner. Their introduction describes Uhlmann’s hemisphere geometry. [Wootters](https://arxiv.org/pdf/quant-ph/9709029#page=4) uses the convex function $g(x^2)$ for concurrence, in bits. The formal argument checks both curvatures including the boundary values.

[Fannes, de Melo, Roga and Życzkowski, Proposition 7](https://arxiv.org/pdf/1104.2271#page=18) bound qubit information by the entropy of the positive matrix with entries $\sqrt{p_i p_j} F_{ij}$. That theorem uses the whole matrix. For two equiprobable pure states with overlap $1/2$, its smaller eigenvalue is $3/8$ and the present expression uses $1/4$. Their separate root-fidelity conjecture concerns a different matrix. See the [signal comparison](SIGNAL_PRIORITY.md).

The result to compare for priority is the sharp function of **one weighted average** for arbitrary finite qubit ensembles, with equality cases. The older ingredients and the pure-state entropy formula are established. This comparison establishes no claim of first discovery. Larger systems can behave differently. For example three equally probable orthogonal signals have $f=1/3$.
