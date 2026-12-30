# Can a stationary clock reliably say that time has passed?

**A minimax problem with no discarded outcomes**

Imagine a device with one binary question. Ask it twice, keeping **both** answers every time. If the answers differ, report that some time passed. Simultaneous tests never give this report. How often can it be guaranteed to work when the delay might be *any* value beyond a chosen resolution?

This tests a physical distinction. A two-level clock can change its answer with certainty at one special time, yet give the same answers again at later times. A reliable report over the entire future is a different demand. No finite quantum clock can give a positive guarantee over unbounded real time. An infinite stationary system with a continuum of frequencies can.

The model here is a ground state, a translated projective question and an energy bound. The time labels can also be those inferred in [INTRINSIC](INTRINSIC.md). Reversing and rescaling the inferred coordinate leaves the answer invariant in the dimensionless units below. No thermodynamic arrow or external ordering of observed events is derived.

## Results at a glance

Let $B$ be the highest allowed excitation **angular frequency**, $T$ the promised separation, and $a=BT$. Let $R(a)$ be the best guaranteed probability of different answers over all delays $|t|\ge T$. In the full line model with $B>0$,

* $R(a)\le 1/2$. It reaches $1/2$ exactly for $a\ge\pi$. At threshold the excitation density in units of $B$ is uniquely $(\pi/2)\sin(\pi x)$ on $[0,1]$. This part is an application of **Logan's theorem**.
* For $0<a\le1/4$ the optimizing excitation law is unique. It has an atom of mass $1-2R(a)$ at the highest frequency, a strictly positive continuous density throughout the upper half of the band, and **nothing below the halfway point**. A convergent equation and a matching bound against every other probability law are proved below.
* For small $a$,
$$
        \boxed{R(a)=\frac{a^2}{4}-\frac{7a^4}{96}
                        +\frac{1849a^6}{92160}+O(a^8).}           \tag{1}
$$
* A [finite computation](ALARM-GRID.md) bounds $R(a)$ with arbitrarily small controlled error at intermediate resolutions as well. One periodic clock provides a lower bound on the optimal **cosine maximum**. Spreading its spectral lines gives an upper bound for it. The order reverses when converting to $R$.
* Keeping just one chosen first answer and measuring the probability of change **conditional** on it gives the different optimum $\tanh^2(a/2)$. That calculation uses an older optimal filter. See [RETURN](RETURN.md). For small $a$ the gain from conditioning is $a^4/32+O(a^6)$, and a preparation can fail to produce the chosen first answer.

The proposed mathematical contribution is the subthreshold minimax solution below and the approximation theorem, subject to a priority check. The change probability is for a single pair of trials on one preparation. The objective fixes the reporting rule. It is neither estimation of the actual delay nor optimization over all multi-time protocols.

## 1. A reduction with no relaxation

Take $\hbar=1$, $0\le H\le B I$, $Hg=0$ a simple unit ground, $U_t=e^{-itH}$ and $P_t=U_t P U_t^*$ for one orthogonal projection. Outcomes act by $P_t$ or $I-P_t$. Write $v=Pg$, $p=\|v\|^2$ and $v=pg+\sqrt{p(1-p)}\,z$ for $0<p<1$. The cases $p=0,1$ give no change. Expanding both mismatch probabilities gives
$$
 d(t)=\|P_tg-Pg\|^2=2p(1-p)\left(1-f_\mu(Bt)\right),\quad
 f_\mu(u)=\int_0^1\cos(ux)\,d\mu(x),                                \tag{2}
$$
where $\mu$ is the distribution of $H/B$ in the unit vector $z$. Thus the best $p$ is $1/2$ whenever the guarantee is positive. Conversely take $H/B$ to act by multiplication by $x$ on $L^2(\mu)$, append a single ground $g$, set $z=1$ on this space, and project on the line of $(g+z)/\sqrt2$. This realizes any probability law without an atom at zero. The same construction works with other $p$ using $\sqrt p\,g+\sqrt{1-p}\,z$.

Consequently, writing $\mathcal P$ for probabilities on $[0,1]$,
$$
         m(a)=\min_{\mu\in\mathcal P}\ \sup_{u\ge a}f_\mu(u),
                  \qquad R(a)=\tfrac12(1-m(a)).                    \tag{3}
$$
Weak compactness and lower semicontinuity give existence. A uniform law has supremum strictly below one for $a>0$. Removing a nonzero atom at zero and renormalizing strictly improves any such supremum, so the minimum respects the simple ground condition. The average of $f_\mu$ over $[0,L]$ tends to $\mu(\{0\})$, by dominated convergence of the sinc kernel. Thus $m\ge0$. These observations also imply $R(0)=0$.

For any purely atomic law there are arbitrarily large lags with $f_\mu$ arbitrarily close to one. Retain a finite set of atoms with arbitrarily high total mass. Their phase vectors at the nonnegative integers have a convergent subsequence by compactness. Taking pairs arbitrarily far apart along that subsequence makes all the retained phases close to one. This rules out even a countably infinite pure point clock for the present guarantee. It does not prohibit a good result for a finite time horizon or for a physically periodic label space.

### Where the older sign theorem applies

The condition $m(a)=0$ is precisely existence of a normalized positive definite cosine transform of type at most one that is nonpositive beyond $a$. [Logan, part II](https://doi.org/10.1137/0514023), as stated and extended by [Gorbachev, Ivanov and Tikhonov, section 1.1](https://arxiv.org/pdf/1904.11328#page=1), gives threshold $\pi$ and unique equality function
$$
      f(u)=\frac{\cos^2(u/2)}{1-u^2/\pi^2}
          =\int_0^1 \frac{\pi}{2}\sin(\pi x)\cos(ux)\,dx .
$$
The singularity at $\pi$ is removable. Uniqueness of the law follows by uniqueness of the Fourier transform on symmetrizing. Thus the half-probability threshold in the box of results is established prior mathematics applied to (2). Below threshold the objective is to minimize a **positive** maximum. Replacing $f$ by $f-m$ would introduce a negative point mass at zero and would invalidate the positivity hypothesis.

## 2. Construction below threshold

The rest of this note proves the small-$a$ theorem. Work on $I=[1/2,1]$ with probability $d\rho=2\,dx$. Put $\omega_j=2\pi j$ for $j\ge1$. Use the sequence norm $\|b\|_*=\sup j^2|b_j|$ and define
$$
 h_b(x)=1+2\sum_{j\ge1}b_j\cos(\omega_j x),\qquad
 V_b(t)=\int_I h_b(x)\cos(tx)\,d\rho(x).
$$
The system of cosines together with the constant is the usual complete cosine system on $I$ in reverse order of the coordinate. With our normalization $V_b(\omega_j)=b_j$.

For $0<q\le 1/32$ consider
$$
 f_{q,b}(t)=(1-q)\cos t+qV_b(t),\quad \|b\|_*\le q.
$$
We will choose $b$ to bring the maximum in every interval $[\omega_j-\pi,\omega_j+\pi]$ exactly to $1-q$. The height at $a$ will then determine $q$.

### A contraction controlling infinitely many returns

First record elementary bounds,
$$
 \|h_b-1\|_\infty\le4q,\qquad \|h_b'\|_{L^1(\rho)}\le12q,\qquad
 |V'_b(\omega_j)|\le(2+14q)/(\pi j)<0.78/j .                       \tag{4}
$$
The first uses $2\sum j^{-2}<4$. The second follows from the $L^2(\rho)$ norm of the differentiated series, at most $2\pi\sqrt{2\sum j^{-2}}\,q$. In particular $h_b$ is absolutely continuous and a positive probability density relative to $\rho$. For the third integrate $x h_b(x)\sin(\omega_j x)$ by parts. The two endpoint terms cost at most $1.5(1+4q)$ and the derivative integral at most $(1+4q+12q)/2$, before division by $\pi j$. Differences of the derivatives at these frequencies are bounded by $5\|b-b'\|_*/j$ by the same argument. All derivatives of $V_b$ have absolute value at most one and differences at most $4\|b-b'\|_*$.

In each interval the unique maximum is at $\omega_j+\delta_j$, with
$$
                              |\delta_j|\le q/j .                 \tag{5}
$$
Outside $|t-\omega_j|\le\pi/3$ the value is at most $(1+q)/2$, below its value at $\omega_j$. Inside, $f''$ is strictly negative. Within $q/j$ of the center it is at most $-0.93$, whereas $|f'(\omega_j)|\le0.78 q/j$. This proves (5) including uniqueness.

Define the update
$$
 (\Phi_q b)_j=-\max_{|d|\le q/j}
    \left[\frac{1-q}{q}(\cos d-1)+ V_b(\omega_j+d)-V_b(\omega_j)\right].  \tag{6}
$$
It subtracts the gain from moving to the true maximum. The bracket has maximum between zero and $(0.78+q/2)q/j^2$ by (4) and Taylor's bound. Thus the ball maps into itself. For two inputs, differences of the last two terms together are bounded by
$$
          (5q+2q^2)\|b-b'\|_*/j^2
$$
by the derivative estimates. Taking maxima cannot increase the uniform difference. This is a contraction, of factor less than $0.16$.

The unique fixed point $b(q)$ therefore solves all the peak conditions at once. It varies continuously in $q$. Explicitly substitute $d=qv/j$ in (6), $|v|\le1$. The quotient $(\cos d-1)/q$ extends continuously at zero. After multiplying by $j^2$ its derivative in $q$ is uniformly bounded there by Taylor's formula. The same uniform bound for the $V$ difference follows from (4) and $|V''|\le1$. Comparing fixed points using the contraction factor gives continuity, including $b(0)=0$.

Finally choose $q$ by the scalar equation
$$
        q\,[1+V_{b(q)}(a)-\cos a]=1-\cos a .                      \tag{7}
$$
For $0<a\le1/4$ there is a solution between zero and $1-\cos a\le1/32$ by continuity and $V_b(a)\ge\cos a$. The resulting law
$$
                  \mu=(1-q)\delta_1+q h_{b(q)}\,\rho              \tag{8}
$$
has supremum exactly $1-q$. Equation (6) controls $t\ge\pi$, and monotonicity of every constituent cosine on $[0,\pi]$ controls $[a,\pi]$. What remains is to prove optimality among **all** laws on $[0,1]$.


## 3. A matching bound without a spectral ansatz

A second distribution will be over **delays**. It places positive mass at $a$ and at every shifted maximum $t_j=\omega_j+\delta_j$ just found. We need coefficients $w_j>0$ for which
$$
             L(x)=\cos(ax)+\sum_{j\ge1}w_j\cos(t_jx)                \tag{9}
$$
is constant on $I$, and no smaller on $[0,1/2]$. This is the part of the proof that excludes a competitor with lines, a singular measure or weight in the lower half of the band.

For a function $G$ on $I$ write $[G]_j=2\int G(x)\cos(\omega_jx)\,d\rho(x)$. Ordinary cosine synthesis has $[\sum w_j\cos(\omega_j x)]_j=w_j$, interpreting the summation index as a dummy. Replacing its frequencies by $t_j$ changes the coefficient map to $I_{\rm seq}+E$ on the weighted sequence space. We claim
$$
                               \|E\|\le6q.                        \tag{10}
$$

**Estimate.** It suffices to take $\|w\|_*\le1$ and
$G(x)=\sum w_j(\cos(t_jx)-\cos(\omega_jx))$. Then
$$
  \|G'\|_\infty\le q\sum(j^{-3}+2\pi j^{-2})<12q,\qquad
  \|G''\|_{L^1(\rho)}<59q .
$$
For the second bound, changing $\omega_j^2$ to $t_j^2$ costs at most $(4\pi+q)q\sum j^{-2}$. In the remaining difference of cosines expand to first order in $\delta_j x$. The linear part is $x$ times an orthogonal sine series of $L^2(\rho)$ norm at most $4\pi^2 q\sqrt{\sum j^{-2}/2}$. The remainder costs at most $2\pi^2q^2\sum j^{-2}$. These bounds imply absolute continuity of $G'$ by convergence of second derivatives in $L^1$. Integrating the cosine coefficients twice by parts gives
$$
       j^2|[G]_j|\le (24+59/2)q/\pi^2<6q,
$$
proving (10).

The desired weights are uniquely specified in this space by
$$
   (I_{\rm seq}+E)w=d,\qquad
   d_j=-[\cos(a\,\cdot)]_j
       =\frac{4a(\sin a-(-1)^j\sin(a/2))}{\omega_j^2-a^2}.        \tag{11}
$$
For $a\le1/4$, $0.049a^2<j^2 d_j<0.16a^2$. For example use $\sin a\ge a-a^3/6$, $\sin(a/2)\le a/2$ and $\omega_j=2\pi j$. By the convergent inverse series,
$$
  \|w-d\|_*\le \frac{6q}{1-6q}\|d\|_*<0.037a^2.
$$
All the weights are positive and $\|w\|_*<0.2 a^2$. Completeness and continuity imply that $L$ is constant on $I$.

For $x<1/2$, compare with $1-x$. The first term of $L(x)-L(1-x)$ is at least $0.49a^2(1-2x)$ by the product formula for the cosine difference and the same sine bounds. For each shifted term use
$$
      |\cos(t_jx)-\cos(t_j(1-x))|
                 \le |\delta_j| t_j(1-2x)/2 .
$$
This follows by factoring out $\sin(t_j/2)$. The sum of absolute errors is at most $0.1a^2 q(2\pi+q)(\sum j^{-2})(1-2x)$, strictly smaller. Hence $L$ has its minimum **precisely** on $I$.

**Conclusion.** Divide (9) by $1+\sum w_j$. Integration against any candidate law gives a weighted average of its returns at permitted delays. For (8) this equals $1-q$, since every selected delay has this value. The support of (8) lies where (9) is minimal. Consequently the average against every other law is at least $1-q$, so its worst return is at least that large. This proves $m=1-q$ and $R=q/2$. It also proves uniqueness of $q$ in (7).

An attaining law must be supported on $I$ and must have return $1-q$ at **every** $t_j$ because every weight is positive. These data determine the law on $I$. Indeed (10) lets one express every finite ordinary cosine polynomial on $I$ by a constant plus a uniformly convergent sum of the shifted cosines, by applying the inverse to its coefficients. Ordinary cosine polynomials are dense in $C(I)$ since $x\mapsto\cos(2\pi x)$ separates points there. Thus all continuous test integrals agree and the law equals (8). This statement determines the spectrum as seen by the prepared question. It leaves degrees of freedom acting away from that vector.

## 4. The expansion

We give coefficients to sixth order because ignoring the small shifts of the maxima first gives a wrong answer at this order. Write $s=a^2$, $d_j^0=V_0'(\omega_j)=(2-(-1)^j)/(2\pi j)$. By (4)–(6), uniformly in $j$ as $q\downarrow0$,
$$
       \delta_j=q d_j^0+O(q^2/j),\qquad
       b_j=-q(d_j^0)^2/2+O(q^2/j^2).                              \tag{12}
$$
For the first equality use $0=-(1-q)\sin\delta_j+qV_b'(\omega_j+\delta_j)$ and (5). Substitute it into (6) for the second. In particular the density has expansion $1-q\sum(d_j^0)^2\cos(\omega_jx)+O(q^2)$ with a uniform zero-integral remainder.

Direct integration gives $\int_I x^2\,d\rho=7/12$, $\int_I x^4\,d\rho=31/80$ and
$$
 S=\sum_{j\ge1}(d_j^0)^2\int_I x^2\cos(\omega_j x)\,d\rho
   =\sum_{j\ge1}\frac{(2-(-1)^j)^3}{8\pi^4j^4}
   =\frac{203}{5760}.
$$
Here the cosine integral is $2(2-(-1)^j)/\omega_j^2$. Split the series by parity and use $\sum j^{-4}=\pi^4/90$. Hence
$$
 V_{b(q)}(a)-\cos a=\frac{5s}{24}-\frac{49s^2}{1920}
                  +\frac{qs}{2}S+O(s^3)
$$
because $q=O(s)$. Inserting this into (7) and matching terms gives
$$
 q=\frac{s}{2}-\frac{7s^2}{48}
        +\left(\frac1{720}+\frac{35}{1152}
                   +\frac{49}{3840}-\frac{S}{8}\right)s^3+O(s^4).
$$
This proves (1). Treating the peaks as exactly $2\pi j$ would omit the $-S/8$ term.

## 5. Boundaries of the claim

* The sharp threshold is prior work. The small positive maximum problem keeps a **nonnegative** spectral law and minimizes the largest real return above a time threshold. Bounding its absolute value, integrated error, first zero or eventual sign changes the optimization. The classical filter problem and [sharp Remez inequality](https://arxiv.org/abs/1809.09726) do not supply the shifted positive-maximum conditions (6) and (9) directly.
* The dual law gives an operational strategy for challenging a claimed guarantee. The bound is proved for all delays. A truncated numerical search alone could miss an eventual return. The frequencies, delayed tests and equality law are idealizations. Sampling a finite list of delays exactly poses separate [aliasing problems](SAMPLING.md).
* The contraction and perturbation estimates above deliberately prove the statement on a specific interval. The optimizer can change form at higher $a$. I have no complete closed-form law throughout $1/4<a<\pi$. The [grid bounds](ALARM-GRID.md) cover that region without this ansatz.


## 6. What the formal proof establishes

[`Band.sharp`](ModularTime/BandOptimum.lean) states the result in terms of actual Hilbert spaces, projectors and unitary groups with a bounded Hamiltonian. It proves attainment, the upper bound and the equality test in one statement, without assuming a spectral representation on either side. The companion theorem `all_clocks` proves the same upper bound without simplicity of the ground. The physical assumptions on the attaining device are in [BandAttainment](ModularTime/BandAttainment.lean) and [LagDevice](ModularTime/LagDevice.lean).

[`Alarm.full`](ModularTime/LateAlarm.lean) proves the greatest guaranteed value over **all positive Borel measures** on the unit band with total mass at most $1/4$, and uniqueness of the measure attaining it, for every real $0<a\le1/4$. No parameter is fitted to a numerical approximation. In Lean the centered measure has mass $p(1-p)$. Multiply the optimal `trial` by four to get the probability law in (8). The variable `level` is $m$, and `guaranteed` is $R$. The proof gives bounds at every $t\ge a$, which also handle negative lags by the even cosine. Frequency scaling to $B=1$ is done on paper.

* [`Small.balance`](ModularTime/LateShape.lean) solves for the peaks. The formal argument eliminates $q$ first by setting $(1-q)/q=V_b(a)/(1-\cos a)$. It contracts directly on $\|b\|_*\le1/32$ with Lipschitz constant at most $1/2$. The positive continuous density and its integral are proved in [LateDensity](ModularTime/LateDensity.lean). Lean indexes the modes starting at zero with `idx j` equal to $j+1$.
* The proof of the second distribution uses [explicit matrix elements](ModularTime/LateEntry.lean) and a [weighted row bound](ModularTime/LateShift.lean) of $7/32$ in place of (10). It proves [positivity of all weights](ModularTime/LateWeights.lean), [separation below the half band](ModularTime/LateSeparate.lean), [optimality](ModularTime/LateSaddle.lean) and [measure determination](ModularTime/LateUnique.lean). The constants in this independent argument suffice for the same interval.
* [`Balanced.clock`](ModularTime/LateAlarm.lean) gives the upper bound and equality criterion for the [two successive projective tests](ModularTime/LagDevice.lean) using the complex spectral law of the centered vector. [`Band.realize` and `Band.attained`](ModularTime/BandAttainment.lean) prove physical attainability inside that model. For any admissible centered measure $\nu$ with no mass at zero and $p>0$, they construct the Hilbert space $L^2(p^2\delta_0+\nu)$, the normalized ground $\mathbf1_{\{0\}}/p$, the orthogonal projection on the constants and the unitary evolution. The [generator](ModularTime/BandGenerator.lean) acts by multiplication by the frequency, is symmetric, positive and contractive, and satisfies the Schrödinger equation with the rotating-frame sign. Its [kernel](ModularTime/BandState.lean) is exactly the ground line. The proof calculates [both quadratures](ModularTime/BandTest.lean) and the minimum over all requested delays.

* [BandCalculus](ModularTime/BandCalculus.lean) and [BandFunctional](ModularTime/BandFunctional.lean) evaluate continuous functions of a bounded positive Hamiltonian and construct the scalar spectral measure using Riesz–Markov–Kakutani. [BandEvolution](ModularTime/BandEvolution.lean) proves equality with the given evolution by uniqueness for the differential equation. [BandSpectral](ModularTime/BandSpectral.lean) removes the known ground contribution. [BandKernel](ModularTime/BandKernel.lean) proves there is no residual atom at zero for a simple ground, even without a gap. The full reduction in both directions appears as `GroundBand.centered` and `Band.realize`.

The coefficient expansion (1), the invocation of Logan's theorem, and the separate convergence argument in [ALARM-GRID](ALARM-GRID.md) are analytic arguments. The formal small-$a$ optimum does not depend on them. The [floating-point reproduction](verification/alarm.py) illustrates the infinite construction. The [rational grid certificates](verification/alarm_grid.py) have a different purpose and can be checked without a numerical optimizer.

