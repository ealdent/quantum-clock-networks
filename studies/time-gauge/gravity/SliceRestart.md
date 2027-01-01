# Restarting the shear test at either time

For the clipped continuum dynamics on the translation-neutral Hilbert space, let
\(G_h(t,x)\) be the Heisenberg evolution of the compressed spatial metric entry
\(q_{01}(t,x)\) from `NeutralPoint.evolved`. Fix the atlas, a window satisfying
`Window` and `WaveBounds`, and the quantization frame and width. Then
`ADM.Slice.Restart.entry_uniform` gives \(C,D,h_0>0\) such that
\[
  \|[G_h(r,x),G_h(t,y)]\|\ \ge C h |t-r|
  \qquad (0<h<h_0,\ |r|,|t|\le D)
\]
for all spatial points \(x,y\). In particular `entry_conflict` excludes commuting
readings at **every distinct pair** in one interval. The separation can shrink
arbitrarily fast with \(h\), in either ordering. Neither endpoint has to be zero.
`Motion.small_windows` gives the window hypotheses for all sufficiently small
positive chart radii. The radius of the time interval and the Planck threshold
are existential.

## Quantitative witness

Write \(Y_h\) for the bounded shear meter, \(U_h(r,t)\) for the propagator from
\(r\) to \(t\), and \(R_h(t)=U_h(t,0)Y_h U_h(0,t)\). The two input vectors in
the original Hilbert picture are
\[
 U_h(r,0)\Omega,\qquad U_h(r,0)\exp(iapY_h/h)\Omega.
\]
The pulse is the exact unitary flow of `Kick.pulse`. Its two preparations
depend on the restart time \(r\) and work simultaneously for all query times
\(t\) in the interval. Let \(C_h(r,t)\) be the second expectation of \(R_h(t)\)
minus the first. At \(t=r\) the difference vanishes exactly. For a moving
Einstein launch `q` with shear momentum \(p\ne0\), write
\(v=2\,\mathrm{speed}=\mathrm{initialSpeed}/a>0\). For every \(\eta>0\),
`secant` proves, on a common small square and for all sufficiently small \(h>0\),
\[
   |C_h(r,t)-v(t-r)|\le\eta |t-r|.
\]
This relative estimate follows from a uniform derivative estimate with the
first time fixed when taking the derivative.

For \(0<L<v\), `robust` gives, uniformly for every bounded operator \(B\),
\[
 L|t-r|\le \frac{a|p|}{h}\|[R_h(r),B]\|+2\|B-R_h(t)\|.
\]
Taking \(B=R_h(t)\) gives `pairs`. Taking any \(B\) commuting with the *exact*
first reading gives `commuting`, a gap of at least \(L|t-r|/2\) in operator norm.
This latter gap assumes the first reading stays exact.

## Uniformity and the metric entry

For any translation-fixed launch label, `cylinder` builds a nonnegative bounded
twice differentiable invariant test from squared distances in finitely many
saturated coordinates. Its sufficiently small sublevel lies in any prescribed
neighborhood of the label. The Heisenberg velocity bound for that test and
unitary transport bound its expectation drift by \(M|t-r|\) uniformly for
small \(h\). The centered anti-Wick estimate then gives `reading` for any
uniformly bounded jointly continuous invariant symbol in the joint limit
\((h,r,t)\to(0^+,0,0)\). Only the auxiliary tests have finite support. The
Hamiltonian and state space retain all modes.

`velocity_near` applies the continuum bracket estimate to the meter. Its
limiting rate is zero on the vacuum and \(v\) on the pulsed launch, by the
vacuum and moving classical correspondence at launch. The pulse commutator
bound transfers the secant estimate to the operator norm. For shear slot 2,
`NeutralPoint.evolved_entry_eq` identifies \(R_h(t)\) exactly with
\(G_h(t,x)\) times a known positive gain bounded above by
\(g_*=\sqrt{2}/(a\exp(2(s-a)))\). Thus `entry_floor` allows
\(C=L/(a|p|g_*^2)\), and `entry_commuting` gives a gap
\(L|t-r|/(2g_*)\). The existence theorem uses `Motion.launch` to supply the
witness and takes \(L=v/2\).

Neutral compression of this linear metric entry equals spatial averaging, so
the point labels do not distinguish local excitations. The product here is
the product of the two compressed operators. Compression need not preserve
products. These are reduced marked-metric results and do not establish a
violation of local spacetime causality or an observer-independent time.
