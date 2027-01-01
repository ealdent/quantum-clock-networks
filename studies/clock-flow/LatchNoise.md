# How much does an almost permanent record cost?

[Study 26](README.md) · [Exact switch](Latch.md) · [Stationary comparison](Archive.md) · [Numerical examples](checks/latch.py)

Two different accuracy specifications give different limits. Allowing a small probability of a wrong answer at late integer ticks lowers the energy cost below the perfect-tick value. Requiring the pointer to remain accurate at **every real delay** after one tick sends the energy cost to infinity as the error vanishes.

Use $\hbar=T=1$, $H\ge0$, $L=\langle H\rangle/(2\pi)$ and an initial state $\psi$ with blank effect $M$ certain. Let $F(t)=\langle\psi,e^{itH}\psi\rangle$. Purification with an inert reference covers mixed inputs. For a false blank probability at most $\epsilon$ at delay $t$, we have
$$
|F(t)|^2\le\epsilon
$$
by Cauchy–Schwarz with $\sqrt M$ and $\sqrt M\psi=\psi$. Testing only one delay on each preparation does not disturb the state before that delay. Conversely choose the rank-one blank effect on a pure seed to attain the overlap probability.

This converse can give an actual pointer for any spectral law. Attach a blank bit, let $P$ project onto the seed on the original space and conjugate $H\otimes I$ by $P\otimes I+(I-P)\otimes X$, where $X$ flips the bit. Exactly the component projected by $P$ leaves the bit blank. The initial energy distribution is unchanged. This construction makes no claim of spatial locality.

For an arbitrarily accurate record with vanishing probability of guessing an unknown date over long windows, see [the missing-digit example](DateGuess.md). It also shows that excluding all clocks with a nonzero long-window success probability, even on finite tensor powers, leaves the following energy infimum unchanged.

## Integer times only

Put $\delta=\sqrt\epsilon$, $0<\delta\le1/2$, $N=\lfloor1/(2\delta)\rfloor$, $H_N=\sum_{j=1}^N1/j$. Denote the least possible mean in units of $2\pi$ by the infimum $L_*$. Requiring the error at **every positive integer**, we obtain
$$
\frac12-\frac{\delta}{\pi}\left(H_N+\frac2\pi\right)-\frac1{4N}
\ \le\ L_*\ \le\ \frac12-\frac{\delta}{\pi}H_N.
$$
In particular the leading reduction from $1/2$ is $\delta\log(1/\delta)/\pi$, including its coefficient.

* For the upper bound use the spectral density $1+2\delta\sum_{j=1}^N\sin(2\pi j x)$ on the first band $0\le x\le1$ in units of $2\pi$. It is nonnegative, has nonzero-frequency integer moments of magnitude $\delta$ through $N$ and zero thereafter. Integration gives the stated mean. Use the pointer described above.
* For the lower bound take the actual folded spectral distribution on fractional energy $x$. Its nonconstant Fourier moments have magnitude at most $\delta$. A continuous minorant of $x$ on the circle is the average of $\{x+y\}-y$ over $0\le y\le b=1/(2N)$. Its constant coefficient is $1/2-b/2$. The $j$th nonconstant coefficient of fractional part has modulus $1/(2\pi |j|)$. Averaging multiplies this by at most $\min(1,1/(\pi |j| b))$. Absolute convergence allows integration against any probability measure. Add both signs and use $\sum_{j>N}1/j^2\le1/N$.

There is also an atomic limit. For $N$ samples at $0,\ldots,N-1$ a single eigenphase of the step has weight at most $(1+(N-1)\delta)/N$. Rephase to put that phase at one. The squared norm of the sum of the $N$ vectors is at least $N^2$ times the weight by orthogonal projection. It is at most $N+N(N-1)\delta$ by the overlap bound. Mix weight $\delta$ on one phase with $1-\delta$ uniform on all $N$ roots to attain it, including the coincident root. There must be a reset in this finite example.

For all positive integers the **total** pure point weight is at most $\delta$. To see why, the continuous part of the spectral probability has Fourier coefficients small outside a set of zero density at each fixed tolerance. Average their squared moduli over $1,\ldots,n$. The normalized geometric sum $n^{-1}\sum_{j=1}^n(z\bar w)^j$ converges to zero off the diagonal. The product measure of the diagonal is zero, so dominated convergence applies. At the same time any finite subset of the atoms returns close to its starting phases with bounded gaps. Finitely many translates of a small neighborhood cover the compact closure of the cyclic subgroup, yielding this recurrence. Intersect the two sets, then let the atomic tail and tolerances go to zero. The overlap bound proves the claim. Mixing $\delta$ at one phase with uniform weight $1-\delta$ on the circle attains it. These examples concern a given blank ray. The stronger [common unread state](Archive.md) has further restrictions.

## Every delay after the switch

[The decaying-error construction](Decay.md) shows that even accuracy on the entire late ray with error tending to zero need not make a date identifiable. The energy cost of accuracy still obeys the following bound.

If the blank probability is at most $\epsilon$ for every $t\ge1$, semibounded energy implies
$$
\boxed{\ \langle H\rangle\ \ge\ \frac{\log(1/\epsilon)}{\pi}\ }.
$$
Indeed $F$ is bounded analytic in the upper half-plane with $F(iy)\ge\exp(-y\langle H\rangle)$ by Jensen. On the real axis its modulus is at most $\sqrt\epsilon$ for $|t|\ge1$, using reflection. Apply the submean inequality for $\log(|F|+\eta)$ after mapping the disk center to $iy$. Integrate the boundary majorant under the Poisson density $y/(\pi(t^2+y^2))$ and take $\eta\downarrow0$. The two tails have total mass $2\arctan(y)/\pi$. Therefore $y\langle H\rangle\ge\arctan(y)\log(1/\epsilon)/\pi$. Let $y\downarrow0$. A positive-measure set of exact zero error is impossible by the same argument.

The logarithmic order can be attained with **all exact grid readings**, control of false writes for $t\le0$ as well, and a freely supplied gate on the payload. Take $m$ independent copies of the uniform band in [Latch](Latch.md), with $m$ odd. Conjugate the sum of the free generators by a single controlled unitary. Apply the gate on the subspace where a majority of date indices are at least 1, identity elsewhere. The law is time independent. The free clock at integer $j$ has every coordinate exactly $j$. At real $t$ the one-copy date probabilities are
$$
\Pr(k)=\frac{\sin^2(\pi t)}{\pi^2(k-t)^2}
$$
with the continuous convention at a grid point. For $t\le0$ the wrong side $k\ge1$ costs at most $\sum_{k\ge1}1/(\pi k)^2=1/6$. For $t\ge1$ reflect about $1/2$. Weight each wrong vote by 2 and each correct one by $1/2$. A wrong majority has product at least 1, and the expected product is at most $(3/4)^m$ by independence.

Tracing out the clock yields a mixture of the intended and the other gate with wrong weight at most $(3/4)^m$, uniformly for inputs with a reference. There is no additional measurement to count votes. The energy is $\pi m$. Hence $m$ of order $\log(1/\epsilon)$ suffices. The lower and upper coefficients in this continuous problem do not match. Also, uniform accuracy for separate readouts does not guarantee an infinite series of invasive measurements will never fail.

[LatchAtom](formal/LatchAtom.lean) proves the finite atom bound and extremal weights. [LatchNoise](formal/LatchNoise.lean) checks witness positivity and the sharp harmonic term with the Fourier estimates as inputs. [LatchVote](formal/LatchVote.lean) sums over all vote strings, and [LatchSwitch](formal/LatchSwitch.lean) verifies the evolution split for the pointer. Fourier analysis, the infinite atom argument, the Poisson bound and continuous model are written.
