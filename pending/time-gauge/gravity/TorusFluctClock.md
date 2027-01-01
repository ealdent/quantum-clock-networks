# A fixed clock in the fluctuations of one torus shear

The [classical solution](TorusStatic.md) at zero shear is a compact
de Sitter slicing. The normalized shape stays fixed. Its [macroscopic
quantum tests](TorusOrbitEnergyStatic.md) have vanishing timing contrast
at small Planck parameter. Nevertheless two yes/no tests of **one**
homogeneous shear recover the change in log scale. They resolve the whole
chosen window using the same initial state and the same two effects
at every \(\hbar\). These tests examine fluctuations on the
\(\sqrt{\hbar}\) scale in physical coordinates.

## Protocol and theorem

Import [TorusFluctClock](TorusFluctClock.lean) and open
`ADM.Quantum.Osgood.Fluct`. Fix any `Atlas s c`, either sign of \(c\ne0\),
any `Window u a`, any positive common shear width \(\rho\) and unit
wave widths. Launch the physical empty-occupation vector at log scale
\(s\). Evolve by `clockU` with the [full nonlinear continued
Hamiltonian](TorusClip.md) at \(\hbar=h>0\). The endpoint is \(s+t\),
\(|t|\le a\). Any one of the five real shears can be selected. Let
\(E_{nm}\) act as \(|n\rangle\langle m|\) on that slot and the identity
on the rest. The two effects in [`yes`](TorusFluctBinary.lean) are

\[
   E_{00},\qquad \tfrac12 I-\tfrac i2(E_{02}-E_{20}).
\]

They preserve translation neutrality. `yes_adjoint` and `effect`
prove self-adjointness and the bounds between zero and the identity.
Use independent preparations for the two settings. Write their success
probabilities as \(P_h\) and \(1/2+Q_h\). For
\(g=(-4/c)e^{-3s}\rho^2\), \(D=g(1-e^{-3t})/3\),

\[
 P_h\longrightarrow (1+D^2)^{-1/2},\qquad
 Q_h\longrightarrow D(1+D^2)^{-3/2}/\sqrt2 .
\]

Convergence includes the first time derivatives uniformly. The second
reading by itself turns around at \(|D|=1/\sqrt2\). It suffices locally
by [`vacuum_shear_clock`](TorusFluctUnitVacuum.lean).
The full pair has the fixed calibration

\[
  \widehat t_h=-\tfrac13\log\left(1-\frac{3\sqrt2 Q_h}{gP_h^3}\right).
\]


[`duration`](TorusFluctClock.lean) proves that for every \(\epsilon>0\),
for all sufficiently small \(h>0\), at once for all five choices of shear
and **all** \(r,t\in[-a,a]\),

\[
  |(\widehat t_h-\widehat r_h)-(t-r)|\le\epsilon|t-r|.
\]

This is a statement about exact probabilities, including arbitrarily
close pairs. It follows from uniform derivative convergence, which is
stronger than a uniform error bound for a single reading. The decoder
has a nonzero tolerance for measurement errors. With \(N\ge1\) independent
trials **per setting**, insert the two frequencies in place of the two
probabilities, centering the second by \(1/2\). For sufficiently small
\(h\) depending on the requested accuracy, [`shots`](TorusFluctClock.lean)
bounds the probability of absolute error at least \(\epsilon\) by

\[
   \frac{1}{2N\,\mathrm{tolerance}(g,a,\epsilon)^2}.
\]

The [tolerance](TorusFluctRead.md) accounts for bias and keeps the
denominator and logarithm argument positive on the good event. On bad
events one may flag any undefined reading as a failure. This does not
improve with \(h\) alone at a fixed trial count. The small-\(h\) threshold
is existential.

## Where the signal comes from

The calculation begins with the exact generator
\(K_t=(-4/c)H_{\rm atlas}(s+t,\cdot)\) after the fixed modewise continuation.
There is no free-field truncation in the evolved state. The homogeneous
momentum term of the true Hessian produces the leading fluctuation
dynamics. Coupling to the rest is controlled as follows.

1. Evaluate \(E=\|q\|_2^2+\|\nabla q\|_2^2+4e^{-4(s+t)}\|p\|_2^2\)
   on the clipped physical free coordinates. Here \(q\) is the TT
   perturbation of the normalized spatial metric. Its [vacuum
   mean](TorusFluctVac.md) is \(O(h^{9/10})\), summing all waves.
2. Write \(T_f\) for anti-Wick quantization. Before estimating
   \([T_K,T_E]\), subtract \((-e^{s+t}/c)T_E\) from the first operator.
   This leaves the commutator unchanged. The subtraction cancels the
   leading spatial derivatives. The [classical derivative sum](TorusFluctSum.md)
   with reciprocal weights and the [excited Hermite rows](TorusFluctComm.md)
   give \(|\langle i[T_K,T_E]/h\rangle|\le C\langle T_E\rangle\).
   [`bracket_estimate`](TorusFluctLimits.lean) passes from finite
   sections to the continuum in operator norm at each fixed positive \(h\).

3. Explicit time dependence contributes at most \(4\langle T_E\rangle\)
   to the absolute derivative. The Heisenberg equation and a two-sided
   Gronwall bound give [`energy_growth` and `evolved_load`](TorusFluctEnergy.lean).
   In particular the evolved vacuum still has mean energy \(O(h^{9/10})\)
   throughout the interval.
4. [Erase just the chosen shear](TorusFluctShear.md). Its Hamiltonian
   increment equals \(2h g e^{-3t}(\Im z_j)^2\) plus a controlled error.
   The erased part commutes with every matrix unit of this shear.
   Moving the polynomial weights onto fixed occupation indices gives
   an [entrywise evolution residual](TorusFluctUnit.md) of order
   \(h^{1/40}\) even with entangled spectators. The exponent describes
   the residual, without a corresponding rate claim for the final decoder.
5. The [infinite hierarchy](TorusFluctODE.md) has a unique bounded
   vacuum solution. Its stability gives the uniform limits. The
   [inverse estimate](TorusFluctRead.md) and [sampling
   bound](TorusBoundarySamples.lean) yield the stated protocol.

## Interpretation and prior results

Quadratic propagation of fluctuations about a classical trajectory has
a long history. See [Hepp](https://denebola.if.usp.br/~jbarata/leituras-recomendadas/Hepp-ClassicalLimitQM.pdf),
[Breteaux on time-dependent Wick dynamics](https://arxiv.org/abs/1102.4018)
and [Ammari and Zerzeri on interacting fields with cutoffs](https://arxiv.org/abs/1210.5441).
The work here checks a particular continued gravitational Hamiltonian,
its exact physical state, and its measured matrix entries. It does not
assume a unitary quadratic propagator on an infinite tower.

The word vacuum has two meanings here. There is no matter in the
Einstein equations. The preparation is also the empty occupation vector
of a **chosen** complex structure. The latter need not be a ground state
of the Hamiltonian. The readout uses its evolution, with \(\rho,s,c\)
known. It recovers log scale relative to a prepared reference, on a
gauge-fixed marked torus. A determination of the expansion rate, a
clock independent of the choice of state, and an explanation of why
this quantization describes nature would require additional arguments.
