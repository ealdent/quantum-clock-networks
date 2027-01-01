# Coherences of the limiting quantum clock

The [critical packet](GowdyVolumeLimit.md) has unit momentum width at carrier $N$. Its spatial wave state depends on clock momentum after propagation. The new limit includes the **overlap amplitudes** of these states. They carry information which a single distribution of readings need not determine.

## A common limit

For the cyclic two-field state $v_N$ write $u_N(t,p)=U_{N+p}(0,t)v_N$, using the comoving propagator of $P+C(t)/k$. Strip off the known $-3k/4$ term. Define

$$
 K_N(t,p,q)=\langle u_N(t,p),u_N(t,q)\rangle .
$$

[`quantum_limit`](GowdyVolumeKernel.lean) covers every refining grid from the earlier result. One subsequence gives both clock laws and $K_N\to K$ uniformly on all compact subsets of $\mathbb R^3$. Offsets $p,q$ range independently over **all** real numbers. [Clipping](GowdyVolumeKernelCrop.lean) finite carriers below $N/2$ is only a proof device. On any fixed compact set it eventually leaves the original kernel unchanged.

At every log area $t$, $K_t$ is continuous, Hermitian and positive semidefinite with $K_t(p,p)=1$ and $K_0(p,q)=1$. The [Hilbert space construction](GowdyVolumeKolRealize.lean) realizes it by continuous unit vectors $e_t(p)$ with dense span in a separable complex Hilbert space. The [isometry](GowdyVolumeKol.lean) $V_t f(p)=f(p)e_t(p)$ preserves the momentum law. For a translation $S_r$ by $r$ it satisfies

$$
 \langle V_t f,S_r V_t g\rangle
  = \int \overline{f(p)} g(p-r)\, K_t(p,p-r)\,dp .
$$

This realization is at each time separately. Its auxiliary Hilbert space is not identified with a continuum space of gravitational waves.

## A constraint across times

The [finite derivative](GowdyVolumeGramBase.lean) is
$\partial_t K_N=i((N+p)^{-1}-(N+q)^{-1})\langle u_N(t,p),C(t)u_N(t,q)\rangle$.
Factoring $C$ into a positive square gives a second positive kernel. For $a\le b\le h$, $0\le h$, the matrix on any finite set of distinct real offsets with entries

$$
 J_{pq} =
 \begin{cases}
 (K_b(p,q)-K_a(p,q))/(i(q-p)) & p\ne q,\\
 (b-a)e^{4h}(12D+2) & p=q
 \end{cases}
$$

is [positive semidefinite in the limit](GowdyVolumeKernelPositive.lean). Here $D$ is the initial energy bound from the packet. On the diagonal we used an upper bound. The proof never differentiates the limit or assumes convergence of the microscopic energy operators.

## An observable consequence

For $F(t,c)=\Pr(G\le c\mid t)$ on the unit band, [the normalized density](GowdyVolumeKernelDensity.lean) is

$$
 \partial_c F(t,c)=\frac{1}{2\pi}\Re
 \int_0^1\!\!\int_0^1 e^{i(3t/4-c)(q-p)} K_t(p,q)\,dq\,dp .
$$

The finite densities converge uniformly for bounded $t$ and **all** $c$. The limit is continuous in $c$, nonnegative and integrates to one. On each interval $a<b$ there are $p\ne q$ in the unit band with $K_b(p,q)\ne K_a(p,q)$. Indeed [equal kernels](GowdyVolumeKernelChange.lean) would translate the whole law by exactly $3(b-a)/4$, contradicting the strictly faster propagation. A pure phase can do this. The conclusion alone does not imply decoherence, surviving entanglement, or uniqueness across subsequences.
