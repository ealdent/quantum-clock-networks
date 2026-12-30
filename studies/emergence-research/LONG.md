# What happens when the clock has room for many readings?

**The information advantage of a sender over a stationary partner tends to zero for long unitary orbits.** Both can carry the equivalent of $\sqrt{e/(2\pi)}\,L$ distinguishable messages to leading order in their Bures-length budget $L$. Here “equivalent” means $\exp(\chi)$ for the Holevo information in nats. It is neither the number of error-free dates nor a one-shot guessing score.

This is a proposed theorem with a written derivation and a [Lean verification map](VERIFICATION.md). The key new candidate is the upper bound for arbitrary date distributions and arbitrary spectra. The equally spaced example uses familiar phase encoding and discrete Gaussian entropy.

## Statements

Let $C_{\rm send}(L)$ be the supremum of $\chi$ over finite-dimensional unitary orbits on $[0,1]$ with one initial density matrix, Bures length at most $L$ and any Borel probability law on the dates. Let $C_{\rm stat}(L)$ require in addition that the average commute with the generator, as in the [short-window study](MIXED.md). The dimension can depend on the budget. A fixed finite clock has a separate dimension ceiling.

For $L>0$, set $c=\sqrt{e/(2\pi)}$. Then
$$
 \boxed{\quad
 \log(cL)\ <\ C_{\rm stat}(L)\ \le\ C_{\rm send}(L)
 \ \le\ \inf_{\beta>0}
 \left\{\beta L^2+\log\left(1+\frac{1}{2\sqrt{\pi\beta}}\right)\right\}
 \ \le\ \log(cL)+\log(1+\sqrt{2\pi}/L).
 \quad}
$$
The last step takes $\beta=1/(2L^2)$. Thus both capacities equal $\log L+\tfrac12\log(e/(2\pi))+o(1)$. In bits, the advantage is between zero and $\log_2(1+\sqrt{2\pi}/L)$. It is at most 0.036 bits by $L=100$. The sharp [small-budget separation](MIXED.md) and this vanishing advantage are compatible. In fact the [separation proof](ModularTime/Separation.lean) now gives
$$
 C_{\rm send}(L)-C_{\rm stat}(L)\ \ge\ \tfrac12(\sin^2 L-4(L/\pi)^2)>0
 \qquad(0<L<\pi/2).
$$
Use equal endpoints and equal populations with gap $2L$ for the sender, then use the lower derivative bound $1/2$ on $x\mapsto h((1-\sqrt{1-x})/2)$. At and just beyond the end, the [three-level trial](../frontiers/path-capacity/FixedSeparation.lean) and the all-length stationary line give
$$
 C_{\rm send}(L)-C_{\rm stat}(L)>0.5002076-2(L/\pi)^2\qquad(L\ge1.5).
$$
Together these show strict separation throughout $0<L\le\pi\sqrt{0.2501038}$. It remains open here whether the two capacities ever coincide at a finite positive budget.

**What is held fixed?** Each source uses a time-independent generator. We charge the full interval even if only a few dates are read. All attempts count. No phase-reference cost is assessed. The upper bound covers unaligned, nonuniform and atomic spectra and dates. No clock period or energy lattice is assumed. The result would need a different proof for driven paths.

## 1. A pure orbit and a heat kernel

This proof isolates the constant. For a pure signal choose an overall energy offset giving second moment at most $L^2$. For a finite date law $q_j,t_j$, form the amplitude matrix
$$
 X_{ij}=a_i\sqrt{q_j}\,e^{-iE_i t_j},\qquad
 \sum |a_i|^2=1,\qquad \rho=XX^\dagger.
$$
For $A=\operatorname{diag}(e^{-\beta E_i^2/2})$ we have
$$
 e^{(S(\rho)-\beta L^2)/2}\le
 \operatorname{Tr}(A\sqrt\rho)\le \|AX\|_1 .
$$
Indeed diagonalize $\rho$ with eigenvalues $\lambda_r$ and columns $U_{ir}$. Jensen's inequality with weights $\lambda_r |U_{ir}|^2$ and exponents $(-\log\lambda_r-\beta E_i^2)/2$ proves the first bound. Zero weights are omitted. The second follows from polar decomposition.

Write $g_t(x)=(2\pi\beta)^{-1/2}e^{-(x-t)^2/(2\beta)}$. The Gaussian Fourier identity gives
$$
 (AX)_{ij}=\int_{\mathbb R} a_i e^{-iE_i x}\sqrt{w(x)}
       \cdot \sqrt{q_j}\,\frac{g_{t_j}(x)}{\sqrt{w(x)}}\,dx .
$$
Thus $\|AX\|_1^2\le(\int w)\sum_j q_j\int g_{t_j}^2/w$ by Hilbert–Schmidt Cauchy–Schwarz. The following choice is the finite-window step.
$$
 w(x)=\begin{cases}
 1&0\le x\le1,\\
 \sqrt2\,e^{-\operatorname{dist}(x,[0,1])^2/(2\beta)}&\text{otherwise}.
 \end{cases}
$$
Its mass is $1+2\sqrt{\pi\beta}$. For **each** $t\in[0,1]$,
$$
 \int g_t^2/w\le\int g_t^2=\frac1{2\sqrt{\pi\beta}}.
$$
For example at the left end put $x=-u$ and remove the common normalizing factor. The outer integral becomes
$$
 \frac1{\sqrt 2}\int_0^\infty e^{-(u^2/2+2ut+t^2)/\beta}\,du
 =\int_0^\infty e^{-(v^2+2\sqrt 2 vt+t^2)/\beta}\,dv
 \le\int_0^\infty e^{-(v+t)^2/\beta}\,dv .
$$
Use $1-t$ for the right end. In the middle the weights are identical. This proves the claimed constant including the finite correction.

## 2. Why this covers mixed clocks and general dates

Write $WW^\dagger=\rho_0$. The [short-step lemma](ModularTime/Predictor.lean) supplies Hermitian matrices $K_n$ with
$$
 \|HW-WK_n\|_{\rm HS}\le L+o(1).
$$
In eigenbases of $H$ and $K_n$, the matrix $W_t=e^{-itH}W e^{itK_n}$ has entries with frequencies $H_i-(K_n)_j$ and unit Hilbert–Schmidt norm. The pure signal given by its vector of entries has second moment at most $(L+o(1))^2$ and partial trace $W_tW_t^\dagger=\rho_t$. Discarding the purifying subsystem cannot increase Holevo information. Apply step 1 and take the scalar limit. For a Borel prior, a finite law preserving every entry of the mean exists by finite-dimensional convexity and compactness. The signal entropy is constant. The [existing formal reduction](../frontiers/path-capacity/PathNodes.lean) even preserves the integrated entropy for a general continuous path.

### Direct mixed proof without assuming a data-processing theorem

Here is another way to check the noncommuting case. Fix an amplitude orbit $W_t$ as above with frequencies $E_{ij}$. Denote the finite-law mean by $P=\sum_t q_t W_tW_t^\dagger$ and set $B_t=W_t^\dagger W_t$. Dampen the entries of $W_t$ by $e^{-z\beta E_{ij}^2/2}$ to get $D_z(t)$. On the strip $0\le\Re z\le1$ use
$$
 F(z)=\sum_t q_t\operatorname{Tr}
       [W_t^\dagger P^{-z/2}D_z(t)B_t^{z/2}].
$$
Inverse powers on kernels are set to zero. At $z=0$ the support projections fix the undamped matrices. Finite spectral expansion gives $F(0)=1$ and
$$
 2\Re F'(0)=\chi-\beta\sum_{ij}|W_{ij}|^2 E_{ij}^2.
$$
The left boundary has $|F|\le1$ by Hilbert–Schmidt Cauchy–Schwarz. On the right boundary $z=1+iy$ write $D_z(t)=\int g_t(x)Y(x)\,dx$ where $Y(x)_{ij}=e^{-iy\beta E_{ij}^2/2}W_{ij}e^{-iE_{ij}x}$ and $\|Y(x)\|_{\rm HS}=1$. For each $x$ set
$$
 Q_t(x)=\operatorname{Tr}[W_t^\dagger P^{-z/2}Y(x)B_t^{z/2}].
$$
Cauchy–Schwarz against $B_t^{z/2}$, of squared norm one, gives
$$
 \sum_t q_t |Q_t(x)|^2
 \le\sum_t q_t\|W_t^\dagger P^{-z/2}Y(x)\|_{\rm HS}^2
 =\|\Pi_P Y(x)\|_{\rm HS}^2\le1,
$$
where $\Pi_P$ projects onto the support. Using the same $w$ as in step 1 now gives $|F(1+iy)|^2\le 1+1/(2\sqrt{\pi\beta})$. The [three-lines derivative bound](ModularTime/Strip.lean) gives the result. This proof uses one predictor for the whole orbit at each $n$.

## 3. Attainment of the leading constant by stationary clocks

Use energies $2\pi k$ for signed integers $k$ with equal phase at the ends of the interval. The uniform time law has a diagonal mean for every pure seed. Its information is just the entropy of the energy probabilities. For a finite cut at $|k|\le m$, a uniform law on $2m+1$ equally spaced half-open dates gives exactly the same mean.

For the written bound, first use $p_k\propto e^{-b(2\pi k)^2}$ on all integers, and choose $b>0$ so that the second moment equals $L^2$. That moment is continuous in $b$, with derivative the negative variance of the squared energy. It tends to zero as $b\to\infty$ and diverges as $b\downarrow0$, since the mass of every fixed interval then vanishes. Gaussian Poisson summation gives
$$
 Z(b)=\sum_{k\in\mathbb Z}e^{-b(2\pi k)^2}
  =\frac{1}{2\sqrt{\pi b}}\sum_{m\in\mathbb Z}e^{-m^2/(4b)}
  \ge\frac{1}{2\sqrt{\pi b}}.
$$
Consequently $H(p)=bL^2+\log Z(b)\ge\inf_{x>0}\{x L^2-\log(2\sqrt{\pi x})\}=\log(cL)$. Symmetric truncation and renormalization reduce the second moment, preserve the zero mean and give converging entropies by the explicit Gibbs formula. Every approximant is an allowed finite clock. This argument establishes a supremum bound without putting an infinite-dimensional clock into the model.

### A strictly better finite realization

The [formal construction](ModularTime/FiniteLimit.lean) also proves the **strict** inequality stated at the start. For $b>0$ the two nonzero dual terms $m=\pm1$ make the Poisson bound strict. Hence some finite sum $Z_F$ already has $bL^2+\log Z_F(b)>\log(cL)$. At $b=0$ take a sufficiently large finite set. For each such set containing zero the inequality persists on an open neighborhood of $b$. Take the union of the sets in a finite subcover of $[0,(1+|\log(cL)|)/L^2]$. This one finite spectrum works everywhere on that interval and beyond it, since $Z_F\ge1$.

If its uniform distribution meets the second moment constraint, use it. Otherwise increase $b$ continuously until its second moment equals $L^2$, possible because the zero frequency is present. The entropy then strictly exceeds the target. For any such finite set choose a uniform half-open date grid longer in count than the largest difference of indices. This kills every off-diagonal entry exactly. The time law has finitely many atoms and every atom is kept.

## Relation to prior results

* [Górecki, Lu, Macchiavello and Maccone, Theorem 3](https://arxiv.org/pdf/2403.10248#page=4) give $\log(1+L)$ for differentiable families in their interval model. They already establish the logarithmic scale under much broader dynamics. Our bound uses the common generator to improve the large-$L$ constant. At some finite budgets their formula is stronger.
* For a uniform full period on an integer spectrum, [Hall's phase and asymmetry bounds](https://arxiv.org/pdf/1804.01343) and the [classical integer entropy bound of Massey](https://www.isiweb.ee.ethz.ch/archive/massey_pub/pdf/BI527.pdf) already give the same leading constant after fixing the period. Indeed, add independent unit-width uniform noise to the integer outcome. Its differential entropy is the original entropy and its variance increases by $1/12$. The Gaussian entropy maximum gives the bound with $\operatorname{Var} k\le L^2/(2\pi)^2$. The lower construction uses standard [discrete Gaussian theory](https://arxiv.org/pdf/1801.02373).
* The question left by these comparisons is whether irregular energies, mixed encodings and a nonuniform prior on a bounded interval can **improve that constant**. The heat-kernel estimate rules this out under the stated assumptions. I found no earlier identical result in the [search](CONSENSUS.md). This is not a claim of priority.

The remaining finite-length problem is to determine the next term, or exhibit a gap that persists at every finite $L$ while decaying to zero. A fixed finite spectrum can perform much worse. In particular a nonresonant spectrum can carry no information at all under a specified exact periodic calibration.
