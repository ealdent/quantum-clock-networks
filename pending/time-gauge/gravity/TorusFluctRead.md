# Two entries recover the fluctuation time

Import `TorusFluctRead` in `ADM.Quantum.Osgood.Fluct`. The sole upstream import is `TorusFluctODE`. For a known nonzero real rate \(a\), fix any finite interval \([-T,T]\). For all sufficiently small \(h>0\), two real entries of the table distinguish every time on that interval. The approximate inverse formula is independent of \(h\).

## What is assumed

`Approx a T R` bounds the complex table entries by one, fixes the exact vacuum initial table and gives a vanishing derivative residual in the specified infinite system, uniformly in time for each fixed pair of indices. These are the hypotheses for the upstream convergence theorem. The results below only use this table. An operator realization of the hypotheses and the statistics of estimating the entries require separate arguments.

## The fixed decoder

`readPair R h t` returns \(P_h=\operatorname{Re}R_{00}(h,t)\), \(Q_h=\operatorname{Im}R_{01}(h,t)\). Write \(D=a(1-e^{-3t})/3\). At the limiting table, `solution_re00` and `solution_relation` give

\[
 P=(1+D^2)^{-1/2},\qquad \sqrt 2\,Q=D P^3.
\]

While \(Q\) alone turns around at \(|D|=1/\sqrt 2\), \(P\) remains positive at every finite time. Thus `recover` and `decode` use

\[
 A(p,q)=\sqrt 2\,q/p^3,\qquad
 \tau_a(p,q)=-\tfrac13\log(1-3A(p,q)/a).
\]

`recover_solution` and `decode_solution` give \(A(P,Q)=D\), \(\tau_a(P,Q)=t\). `Approx.signal_uniform` and `Approx.signal_deriv_uniform` prove uniform convergence of the measured ratio and its derivative to \(D\) and \(a e^{-3t}\). This follows by uniform control of the two entries and their derivatives near the compact limiting curve. The derivative need only exist there. No continuous second derivative is assumed.

## Separation and calibration

Set \(B=|a|(1+e^{3T})\), \(\delta=1/(2\sqrt{1+B^2})\), \(m=|a|e^{-3T}/2\). These last two constants are `floorP a T` and `minRate a T`. Eventually \(P_h\ge\delta\), and the ratio derivative has magnitude at least \(m\). The mean value theorem and a bound on the change of the ratio give `Approx.pair_gain` and `Approx.vector_separation`,

\[
 \max(|P_h(t)-P_h(s)|,|Q_h(t)-Q_h(s)|)
 \ \ge\ \frac{m\delta^6}{4\sqrt2}|t-s|.
\]

`Approx.pair_injective` gives injectivity and `Approx.discrimination` bounds the ambiguity if the same noisy pair is compatible with two times. `Approx.decode_uniform` and `Approx.decode_deriv_uniform` give uniform convergence of the decoded reading \(\tau_h(t)\) and its derivative to \(t\) and \(1\). For every \(\epsilon>0\), `Approx.elapsed_calibration` proves eventually, simultaneously for every pair of times,

\[
 |(\tau_h(t)-\tau_h(s))-(t-s)|\le\epsilon|t-s|.
\]

This also covers separations shrinking with \(h\). `Approx.decode_increasing` fixes the time orientation even if \(a<0\). The exact initial condition gives `Approx.anchor` and hence `Approx.calibrated`, with error at most \(\epsilon|t|\).

## Deterministic error budget

`decode_error` works for any reported pair \(x\), with \(d=\|x-(P,Q)\|_\infty\). Put

\[
 G=\frac{\sqrt2+12 B}{\delta^3},\qquad
 r=\min(1,\delta,m/(3G)).
\]

If \(d\le r\), then \(x_1\ge\delta\), \(1-3A(x)/a\ge e^{-3T}/2\), and \(m|\tau_a(x)-t|\le Gd\). The constants come from the difference of cubes for entries bounded by two and the logarithm estimate on a positive half-line. `Approx.decoder` allows a measurement error of `tolerance a T ε`, namely \(\tfrac12\min(r,m\epsilon/G)\), relative to the actual measured table entries in max norm. For sufficiently small \(h>0\) their discrepancy from the limiting entries consumes less than the same allowance, so the absolute time error is strictly below \(\epsilon\). `Approx.decode_noise` exposes the existential version.

The constants depend on the fixed window and rate. They can deteriorate as the window grows or the rate approaches zero. The proof supplies an explicit tolerance in the measured entries but no explicit convergence rate in \(h\).
