# Polarized Gowdy mode evolution and the information in a field sample

The root module is `GowdyUV.lean` in `ADM.Gowdy.UV`. The main theorems
are `canonical_test` and `observation_contrast`. They answer two different
questions. Does evolution mix positive and negative frequencies by a
square-summable amount? Can one position measurement of the entire
field determine its areal time?

## Coordinates and assumptions

Use the metric polarization field of
[C. G. Torre, *Quantum Dynamics of the Polarized Gowdy T³ Model*, section 2](https://arxiv.org/pdf/gr-qc/0206083#page=4)
with $\ell=1$, $t>0$, and $x$ of period $2\pi$. Take an orthonormal real
sine and cosine pair per positive integer $k=n+1$. The zero mode is
excluded from the ultraviolet question. For either harmonic the exact
mode equations used in `GowdyMode` are

\[
 q'=p/t,\qquad p'=-k^2tq .
\]

`start` specifies data at any $s>0$ by applying the inverse determinant-one
fundamental matrix to the exact solutions based at time one.
`scaled_action` and `raw_action` verify the corresponding transfer on
every solution, without an asymptotic replacement of the mode functions.

Compare the following complex coordinates, with the same convention
at both endpoints in each case.

* The scaled canonical pair is $y=\sqrt t\,q$,
  $\pi=(p+q/2)/\sqrt t=y'$. Write $v=\pi/k$ and use $z=y+iv$.
* In the original canonical variables use $z=q+i p/(\rho k)$, with
  a fixed $\rho>0$. The choices $\rho=1$ and $\rho=s$ are both covered.

The usual real factors $\sqrt{k/2}$ or $\sqrt{\rho k/2}$ multiplying
$z$ cancel between endpoints. For a real matrix
$M=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$,
`Step.action` gives $z'=\alpha z+\beta\bar z$ with

\[
 \alpha=\tfrac12(a+d+i(c-b)),\qquad
 \beta=\tfrac12(a-d+i(c+b)),\qquad
 |\alpha|^2-|\beta|^2=\det M.
\]

## What the ultraviolet bounds prove

For the scaled pair `momentum_deriv` gives
$y''+(k^2+1/(4t^2))y=0$. Define
$\epsilon_k(t)=1/(4k^2t^2)$. The normalized mode energy satisfies

\[
 \frac{d}{dt}\big[(1+\epsilon_k(t))y^2+v^2\big]
 =-\frac{y^2}{2k^2t^3}.
\]

For $s\le t$ the scaled matrix therefore obeys
$M^\top M\le\mathrm{diag}(1+\epsilon_k(s),1)$. The determinant of the
difference is nonnegative. Combining this with $\det M=1$ bounds
the trace excess $\mathrm{tr}(M^\top M)-2=4|\beta|^2$ by
$\epsilon_k(s)^2$. Time reversal gives the uniform estimate

\[
 |\beta_k^{\rm scaled}(s,t)|\le\frac{1}{8k^2\min(s,t)^2}.
\]

This proves absolute as well as square summability. `evolve_comp` and
`evolve_continuity` prove composition and strong continuity on
square-summable complex amplitudes. `beta_continuity` gives continuity of
the antilinear coefficients in the absolute-sum norm. Duplicating the
real harmonic tower multiplies the square sum by two.

For the original pair, if $\rho=s$ the squared modulus has the exact
limit

\[
 \lim_{k\to\infty}|\beta_k^{\rm raw}(s,t)|^2
 =\frac{(s-t)^2}{4st}.
\]

For arbitrary fixed $\rho$ one leading term can cancel at individual
frequencies. `phase_integral` bounds the departure from free rotation
by integrating its exact remainder. For $t>s$ set

\[
 K=1+\frac{1}{4s^2},\quad D=\frac{K |t-s|}{4s^2},\quad
 C=|s-t|D+\frac{t}{4s^2}+K .
\]

Whenever $k\ge1$ and $k|s-t|\ge6C$, `pair_lower` proves

\[
 |\beta_k^{\rm raw}|+|\beta_{2k}^{\rm raw}|
 \ \ge\ \frac{|s-t|}{8\sqrt{s}\sqrt{t}} .
\]

The proof uses $2|\cos\theta|+|\cos(2\theta)|\ge1$.
`raw_square_iff` obtains square summability exactly for $s=t$,
including reverse evolution. The reference $\rho$ stays fixed
during each comparison.

These are the coordinate Hilbert–Schmidt test and continuity results
for the classical symplectic transformations. A Fock space, an
implementing family of unitary operators and a continuous choice
of its phases have not been constructed here.

## What one ideal field sample can reveal

Fix the Gaussian preparation in which $(y,v)$ at time $s$ has two
independent normal coordinates of variance $1/(2k)$ for each real
oscillator, independently across frequencies. `y_pushforward` and
`q_pushforward` derive the position laws by propagating those random
coordinates with the exact modes. This construction provides single-time
position marginals. It makes no assumption of access to both conjugate
quadratures in an experiment and gives no multi-time quantum measurement
rule.

For $P_k=a^2+b^2$ of the scaled transfer and $m=\min(s,t)$,
`position_bounds` gives

\[
 (1+\epsilon_k(m))^{-1}\le P_k\le1+\epsilon_k(m),\qquad
 \sigma_{y,k}^2=P_k/(2k),\qquad \sigma_{q,k}^2=P_k/(2kt).
\]

The original position law therefore gives, almost surely,

\[
 \frac1N\sum_{k=1}^N k q_k^2\ \longrightarrow\ \frac1{2t}.
\]

With two real harmonics let $R_k^2=q_{k,c}^2+q_{k,s}^2$. The same
statistic on the radii converges to $1/t$. The reciprocal of its
limsup is a single measurable estimator. It is independent of the
preparation time and invariant under arbitrary rotations of each pair,
including all shifts of the spatial origin. `robust_pair_reading` proves
simultaneous stability against all additive errors having finite total
squared amplitude, including realization-dependent ones.
`radius_singular` separates the radius laws for different times.
`finite_pairs` excludes a perfect reading on any fixed finite subset.

The scaled position laws have the same null events at all positive
preparation and observation times. The proof uses both row bounds
and compares each Gaussian law with a larger one via a convergent
product likelihood. Hence even two complete scaled harmonic towers
cannot give a perfect time estimate. A measurement of $q$ and a
measurement of $y$ differ by the unknown factor $\sqrt t$. The two
experiments are not related by one time-independent recalibration.

Both position samples almost surely have infinite square sum
(`rough_q`, `rough_y`). Treating these samples as smooth solutions of
the classical Einstein equations would require a separate argument.
The estimator concerns the chosen infinite law of mode positions.
It does not derive the choice of Gaussian preparation, impose the
full quantum residual constraint or solve unrestricted quantum gravity.
