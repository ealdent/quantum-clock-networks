# When every mean momentum is zero

**A vanishing mean on every set of omitted modes still allows complete failure of the classical vacuum constraint.** The example is a pure state on the exact physical space of the [torus quantization](TorusClip.md). It obeys the [particle and frequency bounds](TorusChargeCost.md) at the minimum cost for either branch. A bounded absolute-value test detects the failure.

Import `TorusCounterflowLaw`. Names below belong to `ADM.Quantum.AntiWick.Infinite.Packet.Counterflow`. Write \(h=\hbar\). Choose \(r>0\) small. At each sufficiently small \(h>0\) set
\[
 N=\lfloor r^2/h\rfloor-1.
\]
Fix the polarization and the unit wave vector \(e_1\). The first occupation ket has \(N\) quanta at \(+e_1\) and one quantum at \(-Ne_1\). The other ket reverses every momentum. The kets are orthogonal and each has **exactly** zero total momentum. Let
\[
 \psi_h(z)=\frac{|+\rangle_h+z|-\rangle_h}{\sqrt2},\qquad |z|=1 .
\]
The code uses \(N=2+\max(0,\lfloor r^2/h\rfloor-3)\), keeping distinct sites even outside the small-\(h\) range.

## What the number measurement says

By `weights` and `number_mean` the occupation law has exactly two atoms of weight one half. For every \(h\), each component \(j\) and every finite set of retained sites \(S\), the omitted charge \(D_{S,j}\) has mean **exactly zero** (`zero_mean`). Once \(S\) contains the fundamental and \(N\) lies above all its frequencies, the two omitted momenta are \(\pm hN e_1\). Meanwhile, on **every** outcome of positive weight,
\[
 h\,\#\text{particles}=h(N+1)\le r^2,\qquad
 h\sum_i |k_i| n_i=2hN\le 2r^2
\]
for all sufficiently small \(h\) (`exact_budgets`, `hard_caps`). The compensating quantum has vanishing rescaled particle count and limiting frequency cost \(r^2\).

## What the classical measurements say

Let \(\alpha_\pm\) have just one nonzero label, \(r\) in the corresponding fundamental circular mode. Each number ket localizes at its respective label **modulo translations**. There is just one surviving phase to align. `aligned_zero` uses a torus translation and `localized` bounds the probability of all the wrong radii by the exact finite Gaussian moment estimate.

For every bounded continuous translation-invariant real observable \(F\), `average` gives
\[
 \langle \psi_h(z),T_h(F)\psi_h(z)\rangle
 \longrightarrow \tfrac12(F(\alpha_+)+F(\alpha_-)).
\]
Here \(T_h\) denotes anti-Wick compression. `encode_target` and `small` put both centers in the closed chart for every fixed choice of positive widths, for all sufficiently small \(r>0\). Their residual classical Einstein momenta in direction 1 are \(-r^2,+r^2\), respectively. The bounded [sector measurement](TorusSector.md) `miss` of the distance from zero therefore converges in expectation to \(\min(1,r^2)>0\) (`meter`). The state has chart support and lacks vacuum support (`chart_support`, `no_vacuum`). No single omitted momentum describes it (`no_center`).


## What survives a finite evolution

Allow any `Moves` evolution from [TorusDefect](TorusDefect.md), including the continuum propagator or varying finite sections, with \(|\kappa|\,|\Delta t|\) bounded. `after` proves that for every sufficiently large retained set \(S\) and all sufficiently small \(h\) depending on \(S\), **simultaneously for every** \(q\in\mathbb R\), the evolved occupation law satisfies
\[
 \Pr\{|D_{S,1}-q|\ge r^2/32\}>1/256 .
\]
The constants are sufficient. If the bound failed, applying the transfer estimate backwards would contradict the two separated atoms of the initial law (`spread`). On a family localized at any single label, the omitted charge at each fixed \(S\) concentrates at minus the retained classical sum. Thus `no_label` excludes localization at **any** single label, even without final chart support. When both endpoints have controlled support, [transport of the joint law](TorusChargeLaw.md) also preserves the distribution of the three classical chart charges. In particular `evolved_law` evaluates every continuous real function of the first component in the evolved limit by averaging its values at \(-r^2,+r^2\).

## Can the relative phase be observed?

For [regular measurements](TorusDefect.md), `phase_blind` makes the difference of expectation values tend to zero **uniformly** over both phases. The off-diagonal matrix elements connect branches carrying distinct omitted charges. Fixed-mode probes, their finite products with the clock evolution, and regular norm limits obey this restriction.

There is a sharp boundary. The \(h\)-dependent physical projection \(P_h\) onto \(\psi_h(1)\) returns yes with certainty for phase \(+1\) and no with certainty for phase \(-1\) (`detector_yes`, `detector_no`). It follows that
\[
  \liminf_{h\downarrow0}\|P_h-B_h\|\ge \tfrac12
\]
for every regular operator family \(B_h\) in the first direction (`distance`). The regular effect \(I/2\) attains the distance \(1/2\) at every \(h\) (`fair_regular`, `sharp`). The state is coherent. The loss of its phase information depends on the class of measurements. No exact superselection rule at fixed positive \(h\) follows.
