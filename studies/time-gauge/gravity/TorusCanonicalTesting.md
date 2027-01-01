# Finite-sample accuracy of a repeated clock measurement

Import `TorusCanonicalTesting` and open `ADM.Quantum.Osgood.Quadratic.Canonical.Trials`.
All probabilities are finite sums over the ordered record `Fin n → ι`, with
independent weight `∏ j, p (a j)`. Write \(k=|\iota|\) for the number of outcomes.

## Necessary repetitions

Suppose the one-run laws \(p,q\) satisfy \(q_i\ge m>0\) and
\(|p_i-q_i|\le\varepsilon\) for every outcome. An arbitrary decision rule
votes for the first alternative with conditional probability \(d(a)\in[0,1]\).
If each error is at most \(0<e<1/2\), `testing` gives

\[
 m\log\left(1+\frac{(1-2e)^2}{e(1-e)}\right)
 \le k n\varepsilon^2 .
\]

Only \(q\) needs the positive floor. `testing_quarter` gives the simpler
\(m/2\le k n\varepsilon^2\) at 75% success. `testing_scores` allows two
disjoint successful outputs and abstention. `testing_event` uses membership
in a finite set. `testing_decoder` uses the two failure risks directly.

For \(e\le1/4\), `testing_accuracy` gives
\(m\log(1/e)/2\le k n\varepsilon^2\) whenever two target values are at
distance at least \(2\delta\) and the estimator is within strictly less than
\(\delta\) except with probability at most \(e\) under each law. The target
space may be any pseudometric space. In particular, if the two one-run laws
are within \(L\delta\) coordinatewise, the lower bound scales as
\(\delta^{-2}\log(1/e)\) for fixed \(k,m,L>0\).

The proof uses \(R=\sum_i p_i^2/q_i\). Its product-law value is exactly
\(R^n\) and \(R-1=\sum_i(p_i-q_i)^2/q_i\le k\varepsilon^2/m\).
Under the second product law, the vote centered at \(e\) has second moment
at most \(e(1-e)\) because \(d^2\le d\) and its mean before centering
is at most \(e\). Cauchy–Schwarz against the centered likelihood ratio
yields \((1-2e)^2\le(R^n-1)e(1-e)\) in `testing_power`. This last form
also excludes perfect discrimination at finite \(n\) when \(q\) has full support.

## Sufficient repetitions

`hoeffding_concentration` proves for \(n>0\) and \(\varepsilon>0\)

\[
 \Pr_p(\|\widehat p-p\|_\infty\ge\varepsilon)
 \le 2 k\exp(-2n\varepsilon^2).
\]

`bernoulli_exp` bounds the centered log moment by \(t^2/8\) via its
second derivative. `empirical_exp` factors the product exactly. Summing
the two exponential tests at \(t=\pm4\varepsilon\) over the outcomes
controls any failure requiring at least one large discrepancy.

`hoeffding_near` allows a reference law within \(b\) coordinatewise of the
actual law. For a decoder guaranteed correct at strict reference-law error
below \(\varepsilon+b\), `hoeffding_size` gives risk at most \(e>0\)
whenever \(2n\varepsilon^2\ge\log(2k/e)\). Ties can count as errors.

These statements concern repetitions of a fixed finite measurement with
fresh independent preparations. Applying them to a physical clock requires
the detector's probability floor, variation with time and decoding tolerance.
They do not bound other measurements or collective quantum strategies.
