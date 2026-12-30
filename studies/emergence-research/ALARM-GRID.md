# Bounding a clock over unbounded delays by finite tests

We want the smallest possible value $m(a)$ of $\sup_{t\ge a}\int_0^1\cos(tx)d\mu(x)$ over all excitation probabilities. The guaranteed mismatch is $(1-m(a))/2$ by [ALARM](ALARM.md). A direct time scan can be misleading. A pure point model always returns arbitrarily close to its starting point. Restricting it to one period changes the question. Here is a way to use the periodic calculation while controlling the error on the full line.

## 1. Periodic relaxation and extension

Let $N\ge2$ and $0<a\le\pi$. Write
$$
 m_N(a)=\min_{p_j\ge0,\ \sum_{j=1}^N p_j=1}
  \ \max_{a\le t\le\pi N} f_p(t),\qquad
 f_p(t)=\sum_{j=1}^N p_j\cos(jt/N).
$$
This is a clock with period $2\pi N$. Its circular separation is at least $a$ precisely when reduction modulo that period and reflection give $t\in[a,\pi N]$.

**Finite comparison theorem.** The bounds
$$
 \max(0,m_N(a))\ \le\ m(a)\ \le\
 \max\!\left(0,m_N(a)+\frac{a}{N+1},
                \left(\frac{a}{2\pi N-a}\right)^2\right)           \tag{1}
$$
imply convergence with a known error. One can replace $m_N(a)+a/(N+1)$ on the right by $m_N(aN/(N+1))$. Finite linear programs bound each periodic problem by taking a time mesh, since $|f_p''|\le1$. Including the ends of the interval, a mesh of maximum spacing $h$ underestimates the maximum by at most $h^2/8$. This follows from interpolation between adjacent values with second derivative bounded by one.

### Rounding frequencies without losing control of all delays

Given any law on $[0,1]$, round each $Nx$ to the two adjacent integers using linear interpolation weights. Keep zero temporarily. Write $\mathrm{sinc}(z)=\sin(z)/z$, with value one at zero. The rounded cosine transform is
$$
 \widetilde f(t)=\sum_{k\in\mathbb Z}
       \mathrm{sinc}^2\bigl(t/(2N)+\pi k\bigr)\, f(t+2\pi Nk).     \tag{2}
$$
Indeed on $u\in[0,1]$ the periodic extension of
$e^{-i\theta u}(1-u+u e^{i\theta})$ has Fourier coefficients
$\mathrm{sinc}^2(\theta/2+\pi k)$ by direct integration. The series converges absolutely and equals the function everywhere, so the coefficients sum to one at $u=0$. Set $\theta=t/N$ and $u$ equal to the fractional part of $Nx$, restore the phase $e^{i\theta Nx}$, integrate and take real parts. This proves (2).

All the weights are nonnegative. In the required circular range all the arguments on the right have magnitude at least $a$. Dropping any zero line and renormalizing can only decrease the upper bound. If the original spectrum was all zero the inequality is immediate. Thus $m_N(a)\le m(a)$. The additional lower bound zero follows from ordinary long-time averaging.

### Suppressing recurrences while keeping positive frequencies

Symmetrize any periodic law on $[-1,1]$, convolve with the sum of two independent uniform laws on $[-1/(2N),1/(2N)]$, then divide every frequency by $1+1/N$ and take absolute value. This stays in $[0,1]$ with no zero atom. Its cosine transform at $t$ is
$$
       f_p(u)\,\mathrm{sinc}^2(u/(2N)),\qquad u=tN/(N+1).
$$
For $t\ge a$, if $u$ reduces into the permitted circular range the answer is bounded above by the periodic maximum or zero. If $aN/(N+1)\le u<a$, use $|f_p'|\le1$. At all remaining arguments $|u-2\pi Nk|<a$ for some positive integer $k$. There $\mathrm{sinc}^2(u/(2N))\le(a/(2\pi N-a))^2$. This proves (1), including the variant by moving the lower endpoint of the periodic problem.

**Alternative for actual certificates.** Leave the line at one unchanged, spreading only the other lines by the two uniforms. There is no need to rescale, since every other line is at most $1-1/N$. The transform is
$$
        K(t)f_p(t)+(1-K(t))p_N\cos t,\qquad K(t)=\mathrm{sinc}^2(t/(2N)).
$$
If $p_N$ and the whole permitted periodic response are both at most $M\ge0$, then the continuous-law maximum is at most $M+(a/(2\pi N-a))^2$. This is convenient when a large atom at one is expected.

## 2. When can the periodic model force at least half?

The critical **angular** gap is $\alpha=\pi/(N+1)$. For any trigonometric polynomial with these $N$ cosines and zero constant term, the average on the $N+1$ angles $(2k+1)\alpha$ vanishes. If the polynomial were nonpositive everywhere outside a smaller central arc, it would have a double zero at every one of these points. That exceeds its possible $2N$ zeros counting multiplicity. At equality all of them must still be zeros and the $N-1$ interior ones must be double. This determines the polynomial up to scale.

Indeed put $p_j$ proportional to $\sin(j\alpha)$, positive for $1\le j\le N$. The recurrence for adjacent sine coefficients gives
$$
  2(\cos\theta-\cos\alpha)\sum_{j=1}^N\sin(j\alpha)\cos(j\theta)
       = \sin\alpha\,[1+\cos((N+1)\theta)] .
$$
It is nonpositive on the required arc, including the removable endpoints by continuity. Thus $m_N(a)\le0$ precisely for $a\ge N\pi/(N+1)$, and (1) yields the line threshold on taking the limit with fixed $a$. The underlying sign argument is covered by more general trigonometric results, including [Ismoilov](https://arxiv.org/abs/2606.02299). The continuous threshold and equality case are due to [Logan](https://doi.org/10.1137/0514023). We use these points of contact to check the two models.


## 3. Certified examples

These are bounds on the optimal **unconditional probability of differing answers** over the real line. Each row encloses that one number. The lower endpoint is a guarantee from an explicit spectral law. The upper endpoint excludes all competitors in the stated energy band, including continuous spectral measures.

| $BT$ | Lower bound | Upper bound |
|---:|---:|---:|
| 0.25 | 0.01528442 | 0.01534554 |
| 0.50 | 0.05817428 | 0.05823578 |
| 1.00 | 0.19262826 | 0.19269371 |
| 1.50 | 0.33163797 | 0.33171345 |
| 2.00 | 0.42935425 | 0.42944060 |
| 2.50 | 0.48131991 | 0.48141397 |
| 3.00 | 0.49916749 | 0.49926425 |

The [witness file](verification/alarm-grid.json) contains positive integer delay weights, entered sparsely by tick, and nonnegative spectral weights for $N=128$. Normalize each list by its own total. [The checker](verification/alarm_grid.py) uses only Python's standard library on the default verification path. The optional `--solve` step uses floating point linear optimization to propose weights. The proof does not rely on solver tolerances or claimed optimality.

* For a lower bound on $m$, form the delay-weighted average for each of the $N$ individual cosines. All the selected times lie between $a$ and $2\pi N-a$. Their minimum column average bounds the worst periodic return from below for any mixture. Use (2) to apply the same bound to every real-line model.
* For an upper bound on $m$, check the spectral mixture at every step of $1/32$ starting at $a$ and extending beyond $\pi N$. Bound between ticks using $h^2/8$. Include the last spectral weight in the maximum, then apply the alternative spreading formula with $6<2\pi$.
* To check the arithmetic let $S=10^{20}$. All fundamental angles have magnitude below four. The checker evaluates the cosine series through degree 50 in integer units of $1/S$. The first omitted term costs at most one unit. Each positive Taylor term rounded down recursively is off by at most three units, using the recurrence in the source. Thus the first cosine is within $80/S$. Compute its multiples by the cosine recurrence. The computed values are checked to stay within two in magnitude, so each recurrence has a residual at most $321/S$ relative to the exact first coefficient. A residual propagated $k$ positions is amplified by at most $k+1$ by $|\sin((k+1)x)/\sin x|\le k+1$, including the limiting values. The bound $2000N^2/S$ covers the entire row, the starting error and every positive normalized average. The final fractions are rounded outwards.

A small worst-case change probability does not mean that no change can be seen. It concerns one binary comparison when the delay may be arbitrarily large and is chosen adversarially. The [conditional version](RETURN.md) and the [test of the excitation signs](TWO-SIDED.md) answer different experimental questions.

