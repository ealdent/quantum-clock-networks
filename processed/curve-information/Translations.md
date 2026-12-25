# High-power capacity of real optical amplitudes and translated wave packets

This complements [the low-power calculation](Optics.md) and [the singularity of the optimal optical input](readout/OpticalSupport.md). The finite bound here holds even when the input distribution is singular.

## A finite bracket and a limit

Let $|x\rangle$ be a coherent state with real amplitude $-A\le x\le A$, $A>0$. Write $L=2A$ and $C(A^2)$ for the optimized Holevo information in nats. Then

$$
\boxed{
\log L + \tfrac12\log(e/(2\pi))
\ \le\ C(A^2)\ \le\
\log(L+\sqrt{2\pi e}/2)+\tfrac12\log(e/(2\pi)).
}
$$

The lower bound uses a **uniform** input. Thus the loss from using the uniform law is at most $\log(1+\sqrt{2\pi e}/(2L))$. In particular $C(t)=\tfrac12\log(2et/\pi)+O(t^{-1/2})$ as $t\to\infty$. The exact optimal input can be singular at each finite $t$ while its rescaled measures approach uniformity weakly.

In position units the real signals have Gaussian wavefunctions with position **variance** $1/4$ centered at $x$, and momentum variance one for $[X,P]=i$. Their overlap is $e^{-(x-y)^2/2}$, so $L$ is also their Bures length. Under any input law the momentum density of the average is fixed. The position outcome is the input plus independent Gaussian noise $Z$ of standard deviation $\sigma=1/2$.

For any output density operator the Frank–Lieb mixed-state entropic uncertainty inequality [1] in these units gives
$S\le h(X)+h(P)-\log(2\pi)$ for finite marginal entropies. This step is essential since $X$ and $P$ are incompatible measurements. For this family $h(P)=\tfrac12\log(2\pi e)$. The classical McKellips bound [2] gives $h(X)\le\log(L+\sqrt{2\pi e}\sigma)$.

For completeness let $W(y)=0$ on the input interval and $W(y)=\mathrm{dist}(y,[-A,A])^2/(2\sigma^2)-1/2$ outside. The density $q_A=e^{-W}/(L+\sqrt{2\pi e}\sigma)$ is normalized. At every fixed input the expected $W$ is nonpositive. Beyond each boundary the conditional excess $u\ge0$ has half-normal density tilted by the decreasing factor $\exp(-bu/\sigma^2)$, where $b\ge0$ is the distance to that boundary. Its second moment is at most $\sigma^2$ by opposite monotonicity. Hence
$$
h(X)+D(\operatorname{law}(X)\Vert q_A)\le\log(L+\sqrt{2\pi e}\sigma).
$$
This proves the upper bound with an explicit nonnegative penalty. The lower bound follows from the general result below with a standard Gaussian momentum density.

Consequently if inputs achieve information within $\epsilon$ nats of capacity, the total variation distance of their noisy position outputs from uniform on $[-A,A]$ is at most
$$
\sqrt{\tfrac12(\epsilon+\log(1+\sqrt{2\pi e}\sigma/L))}
+\frac{\sqrt{2\pi e}\sigma}{L+\sqrt{2\pi e}\sigma}.
$$
Use Pinsker's inequality and the exact distance between $q_A$ and uniform. For the inputs rescaled by $A$, the additive noise tends to zero in mean absolute value. This proves weak convergence to uniform on $[-1,1]$ as $A\to\infty$ and $\epsilon\to0$. Total variation convergence of the *inputs* would contradict their singularity for exact optimizers.

The same bracket method gives a meaningful receiver comparison. Optimized ordinary position readout lies between $\log L-h(Z)$ and $\log(L+\sqrt{2\pi e}\sigma)-h(Z)$ by uniform signaling and the above upper bound. The difference between optimized Holevo rate and optimized position readout tends to $1-\log 2$ nats. This comparison only addresses that receiver in this peak-constrained problem.

## Translation theorem

Let a fixed normalized Schwartz wavefunction $\psi$ on $\mathbb R^d$ be translated by a vector $x$ in a compact set $D$ of positive Lebesgue volume $V$. Use the unitary Fourier transform with phase $-ip\cdot x$, and let $q(p)=|\widehat\psi(p)|^2$. For a uniform input, the weighted Gram operator on $L^2(D,dx)$ has kernel
$$
K(x,y)=\frac1V\int q(p)e^{ip\cdot(x-y)}\,dp .
$$
It has the same nonzero spectrum as the average output. Its entropy satisfies
$$
\boxed{S(K)\ge\log V+h(q)-d\log(2\pi).}
$$

Indeed $K$ is the compression to $D$ of a Fourier multiplier with symbol $m(p)=(2\pi)^d q(p)/V$ (replace $p$ by $-p$ if the opposite Gram convention is used). For each normalized eigenfunction extended by zero, its eigenvalue is the mean of $m$ under its Fourier probability density. Scalar Jensen for $-u\log u$ bounds its entropy contribution from below by the mean entropy integrand. Summing in a complete orthonormal eigenbasis gives the formula since $\sum_j|\widehat u_j(p)|^2=V/(2\pi)^d$ by Parseval applied to the restricted plane wave. Both signs of $m\log m$ are integrable. Null eigenvectors cause no difficulty.

For dilates $D=R D_0$ with $R\to\infty$, the bound is asymptotically exact over **all** priors. Position has the distribution of the input plus the fixed noise $Z$ of density $|\psi|^2$. For the scaled position $Y=X/R$, take a comparison density proportional to $\exp(-R\,\mathrm{dist}(y,D_0)^2)$. Its normalizer tends to $|D_0|$ by dominated convergence, and the mean exponent cost is at most $\mathbb E|Z|^2/R$. Therefore $h(X)\le\log |D|+o(1)$ uniformly in the input law. Momentum is unchanged. Apply the same Frank–Lieb bound in $d$ dimensions. As above the relative entropy penalty implies that all asymptotically optimal rescaled inputs converge weakly to uniform. No smoothness or convexity of the boundary of $D_0$ was used.

This statement concerns translating one fixed pure signal. If one additionally fixes its positive definite momentum covariance, the leading constant is maximized by Gaussian momentum density by the classical entropy inequality. A phase of the momentum wavefunction does not affect the Gram kernel.

## Sources

1. Frank & Lieb, [Entropy and the uncertainty principle](https://arxiv.org/abs/1109.1209). Converting the Fourier convention to $[X,P]=i$ produces $d\log(2\pi)$.
2. The classical amplitude-constrained Gaussian upper bound is due to McKellips. See [Thangaraj, Kramer & Böcherer](https://arxiv.org/abs/1511.08742) and [Dytso et al., Eq. 48](https://pmc.ncbi.nlm.nih.gov/articles/PMC7514682/). The elementary proof above retains the relative entropy penalty.

The translation and peak-power asymptotic arguments are written proofs. No novelty claim is made for the underlying entropy inequalities or compression technique.
