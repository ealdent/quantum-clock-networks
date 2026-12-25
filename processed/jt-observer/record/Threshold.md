# When a clock-bin projection has to leave detectable evidence

We can remove the specific two-packet signal assumption from the [interior detector](README.md) if we have a bound on the gain spread. Here the projected quantity is the *geometric* log reading, in contrast with the [material current measured in the analogous field test](../local/README.md).

Assume disjoint equal-width bins of $S$ of width $d$ on the log line, and nonselective projection onto those bins. Let $g_0$ be a calibrated gain offset and let
$$
v\ \ge\ \frac{d^2}{\hbar^2}\,\mathbb E[(G-g_0)^2]
$$
stand for an upper bound on the undisturbed source class. The class permits every normalizable packet within that bound. Use the four-mode apparatus, with fixed product parity bias $0<\eta<1$ and access to gain through $F$ as in the detector study. Then a single fixed bit test with a uniform positive gap exists **if and only if**
$$
\boxed{v<\pi^2.}
$$

For every positive integer $n$ implement the response $z=\cos[(G-g_0)d/(n\hbar)]$ on the existing bit. Before pinching its mean as a field observable is at least $1-v/(2n^2)$. After pinching, translation by a cell of size $d/n$ loses every link crossing a bin boundary. At each offset within a cell the remaining links are disjoint chains of $n$ sites, with possible spectator multiplicities. The constant gain offset gives each link a phase removable by a diagonal change of basis. For amplitudes $a_j$ the sum of real nearest-neighbor products is bounded by
$$
\sum_{j=1}^{n-1}|a_j||a_{j+1}|
\le \cos(\pi/(n+1))\sum_{j=1}^n|a_j|^2 .
$$
This is the [chain bound checked in Lean](../local/Ray.lean). Integrate over offsets and sum over bins. The actual bit scores at least
$$
\frac12+\frac{\eta}{4}\left[1-\frac{v}{2n^2}-\cos\!\frac{\pi}{n+1}\right].
$$
The bracket is positive for some finite $n$ whenever $v<\pi^2$, since $2n^2(1-\cos(\pi/(n+1)))$ tends to $\pi^2$. The bound applies even to two different unknown source members in the respective hypotheses.

At $v=\pi^2$ a sine on one entire bin, zero elsewhere, with phase $e^{-ig_0s/\hbar}$ has this exact second moment and is fixed by the pinching. Its weak first derivative is square integrable. Its translate gives a second such state, and their mixture can have both bins occupied. Neither an ideal apparatus nor a different report can separate that common state. The threshold is unchanged if the tests include only smooth packets in the common form domain and $v>\pi^2$ by approximation. At the equality case smooth approximation from above alone does not prove membership under a strict moment restriction. If needed, mix the approximants with a broader smooth low-moment packet by weights tending to zero to restore the bound. This proves failure of a uniform gap for the resulting mixed class.

**An upper cap.** This proof also gives a conditional packet statement on a log half-line. Use the derivative quadratic form of wavefunctions extended by zero, so a finite bound requires a zero boundary trace. Replace the cosine by its compression to the allowed half-line. This is a self-adjoint contraction that can be substituted in the bit involution of the detector study by spectral calculus. The extension by zero gives the same lower bound on the coherent side. A truncated boundary chain cannot increase the maximum above the full-chain value. A complete bin away from the cap gives the converse. This requires access to the compressed displacement observable, and uses a quadratic form, **not** a self-adjoint translation generator on the half-line. It is not a derivation of that access from a gravitational boundary action.
