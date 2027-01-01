# A moving Einstein metric clock on the history line

Import `SliceSignal` and open `ADM.Slice.Signal`. Fix a homogeneous vacuum launch
`q : Launch u a j p T ε γ`, gauge `b : Gauge u` and spatial point `x : X`.
`examples` supplies such launches at arbitrary starting log scale \(s\), on either
nonzero branch \(c\), in any of the five shear directions \(j\), with arbitrarily
small nonzero kicks. The construction uses the given smooth history.

## Geometry and scalar recovery

`segment q` verifies all components of the full atlas equations and `charge q`
verifies zero charge. Let \(\tau(v)=\max(-T,\min(T,v))\). The multiplication
coordinate is \(\eta\), and at observation time \(t\) the sampled event is
\((\tau(\eta+t),x)\). `ricci` gives
\[
 \operatorname{Ric}_{ik}(\tau(v),x)
   = \frac{3c^2}{16}\,g_{ik}(\tau(v),x).
\]
The differentiation is performed on the smooth vacuum spacetime before
sampling. The clipped history is only a continuation of the readings.

`spatial` extracts \(g_{ik}\) for spatial indices directly from the spacetime
line element. Homogeneity identifies contraction at any one point with the
normalized torus average (`mix_avg`). With \(B_j\) the fixed trace-free basis
matrix, define
\[
 D=\tfrac13\delta^{ik}g_{ik}=e^{2(s+\tau)},\qquad
 N=a^{-1}B_j^{ik}g_{ik}=D P,\qquad
 P=\text{Readout.pointer}(u,a,\gamma,j,\tau).
\]
`mix_third`, `mix_weight` and `value_eq` prove these identities. The shear
signal satisfies \(|P|\le 1/4\). Write \(v_*=a^{-1}\mathrm{initialSpeed}/2>0\).
On \([-T,T]\), the normalized readout increases at least at rate \(v_*\).
Even the fixed linear combination \(D+N=D(1+P)\) increases at least at rate
\(e^{2(s-T)}v_*\) by `mix_rate`. Its weights `ruler a j` require no knowledge
of the observation time, gauge, spatial point or kick magnitude.

## Physical operators and packets

`combine_eq` expresses a translated bounded multiplication operator as a
fixed finite linear combination of the entries of `Fiber.segment_block`.
`combine_local` and `combine_fits` prove its spatial double-commutant condition
and `Fits` on the whole observation window. `combine_gap` transfers the real
lower rate to operator norm. `component_ne` also gives a separating individual
spatial entry for each pair of times, allowing the entry to vary with the pair.

`display q t` is the translated normalized shear. `inverse_third` and
`display_equation` show exactly \(D^{-1}N=P\) at operator level. `display_local`
and `display_fits` use that same block. `fixed q` is a single time-independent
self-adjoint detector, with `fixed_view` giving its Heisenberg evolution.
For \(r,t\) in the observation window,
\[
 v_*|t-r|\le \|\mathrm{display}(t)-\mathrm{display}(r)\|
 \le 4v_*|t-r|.
\]
The upper estimate holds globally.

`component_packet` tracks all sixteen covariant entries simultaneously and
uniformly on the window on the universal unit packets `Shift.packet n`.
`fixed_error` bounds the detector residual on the evolved state by
\(4v_* /(n+1)\). In the multiplication representation, `fixed_action`
identifies the real spectral value, and `decode_packet` proves that almost
every point where the evolved state is nonzero yields time error at most
\(1/(n+1)\) with the existing neutral clock decoder. `decode_robust` adds at
most \(2\delta/v_*\) for scalar reading error \(\delta\). This is a support
estimate for a multiplication observable. No additional finite apparatus
model or finite-energy property of the compactly supported packets is assumed.

## What this example establishes

`comparison` uses the identical classical pointer and launch in two Hilbert
spaces. The history-line packets track it as \(n\to\infty\), with an exact
`Fits` family throughout. The neutral anti-Wick packets track it as
\(h\downarrow0\), while that meter can fit any fixed candidate geometry at
only countably many times for sufficiently small \(h\).

The history-line observables at different times commute. The sharp endpoint
clip leaves a corner at the translated position \(\eta=T-t\) for every \(t\).
`bend` and `display_not_differentiable` prove that the display is nowhere
operator-norm differentiable. `no_bounded_view` and `no_bounded_compression`
therefore exclude an exact local realization of this clipped operator by
a norm-continuous bounded Hamiltonian path, even with a fixed isometric
compression. The corner argument depends on clipping. The translation
group itself is strongly continuous and has no bounded generator.

The history and its time translates are inputs. The operator family samples
one point \(x\) and is homogeneous in the spatial block label. The verified
locality condition is `GraphLaw` together with `OnBox` and `Realized`.
This calculation supplies neither a representation of all lapse and shift
generators on the history Hilbert space nor a derivation of the history from
quantum metric dynamics. It establishes no unitary equivalence with the
neutral torus dynamics.
