# Moving homogeneous geometry in the quantum torus model

Import `TorusMotionFlow` and open `ADM.Quantum.Motion`. For propagation alone, import `TorusMotionFlowPropagation`.

A moving vacuum Bianchi I trajectory gives a clock in the full clipped quantum system under three classical estimates on the excess Hamiltonian. The quantum evolution retains every wave site. The reference trajectory is homogeneous. In particular, only its five shear positions and five shear momenta can move besides the scale.

## Inputs and time convention

Fix an atlas `u : Atlas s c` and an admissible window `w : Window u a`. The observation time \(t\) is elapsed log scale, so the scale coordinate at observation is \(s+t\). The clock multiplier in the classical generator is \(-4/c\). The anti-Wick evolution uses this multiplier divided by \(h\).

On the closed chart `domain s a`, let \(d\) denote the strong state. Write \(d_0=\mathrm{low}(d)\) for the state keeping the scale and all ten shear coordinates and erasing only the nonzero wave modes. The excess is
\[
 R(d)=H(d)-H(d_0).
\]
The new hypothesis `b : WaveBounds u a` in `TorusMotionFlowBase` has three fields.

* `nonneg` gives \(R\geq0\).
* `slots` gives \(q_i^2,p_i^2\leq C_i R\) separately for every real wave quadrature. These are the stored coordinates before multiplication by the Fourier envelope. No uniformity in \(i\) is required.
* `slope` bounds \(|dR(d)[v]|\le C_D\Phi_D(E)\) for every \(D\ge1\), \(R(d)\le E\le D/e\) and every low direction `low v = v` of norm at most one. Here \(\Phi_D(E)=E\log(D/E)\), with value zero at zero. Low directions include time.

This layer leaves those estimates to the classical analysis. It derives the propagation hypotheses, including the infinite sum in the transport inequality, from them.

For a smooth solution `h : TorusAtlas.Homogeneous.Trajectory u d₀ ε γ` starting at scale \(s\), use `segment_of_trajectory h hs hT ha he hb` with \(0\le T\le a\), \(T<ε\) and \(\|(\gamma(t)).2\|\le a/4\) for \(|t|\le T\). Alternatively `positive_segment h hs hb` supplies a positive \(T\) if the initial norm is strictly less than \(a/4\). Denote the resulting proof by `q : Segment u a T ε γ`.

## Transport argument

`energy u T ε γ` is a single cost function on the weak chart. `q.energy_at` identifies its value at the weakened state of scale \(s+t\) as
\[
 E = R + \sum_{j=1}^5 (b_{q_j}^2+b_{p_j}^2),
\]
where the \(b\)'s are the differences from the shear coordinates of \(\gamma(t)\). The proof extends the trajectory by a smooth cutoff of its time argument. The extension agrees on a neighborhood of the whole closed segment, including its endpoints. No solution beyond the original open existence interval is required.

`q.path w b` supplies `StrongPath`. The excess controls each fixed wave slot while the finite sum controls the low displacement. `q.regular w` supplies `RegularError` using chart smoothness and the existing rapid wave derivative estimate. The key identity `q.wave_jet` says the cost derivative in every pure wave direction is exactly the Hamiltonian derivative there. Thus in `q.cancel` the two terms of each wave contribution to the Darboux bracket cancel **before summation**, including at active radial clips.

Write \(A=(-4/c)dH(d)\), \(A^*=(-4/c)dH(\gamma(t))\), and write \(J_j\) for the product of the two scalar clip derivatives for shear pair \(j\). `q.transport` proves the remaining expression is
\[
 \partial_r R+\sum_{j=1}^5
 \left[(R_{q_j}+2b_{q_j})J_j A_{p_j}-2b_{q_j}A^*_{p_j}
 -(R_{p_j}+2b_{p_j})J_j A_{q_j}+2b_{p_j}A^*_{q_j}\right].
\]
The moving center terms use the actual homogeneous ODE. When \(\sqrt E<a/16\), the inner-quarter margin forces the shear clips into their identity region. Otherwise their derivative cap \(J_{\max}\) gives
\[
 |J_j-1|\le (J_{\max}^2+1)(16/a)\sqrt E .
\]
The clock differential is Lipschitz on the compact convex weakened chart. Compare first at \(d\) and \(d_0\) using `slope`, then at \(d_0\) and \(\gamma(t)\) using the Lipschitz bound. The latter two states have distance at most \(\sqrt E\). The resulting difference \(|J_j A-A^*|\) in each low direction is bounded by \(C_1\sqrt E+C_2\Phi_D(E)\). The shear gaps multiplying this expression are bounded both by \(\sqrt E\) and by \(2a\). Compactness allows a fixed \(D\ge1\) with \(E\le D/e\), hence \(E\le\Phi_D(E)\). This proves `q.nine w b`, the required `BoundNine` on the entire continuum, with no assumption that the quantum states avoid the saturation region.

## Evolution and launch

For arbitrary fixed frame `β` and shear width `ρ`, `q.propagation w b β ρ` supplies one orbit-minimized detector family that proves `Osgood.Propagates` for every `ψ` localized at `label β ρ γ 0`. `q.prepared` gives existence with `Packet.Initialized`. For a direct launch take `q.packet β ρ`, the normalized neutral projection of the coherent state centered on the actual initial displacement. There are only five possible nonzero amplitudes in that center. `q.localized β ρ` and `q.coherent w b β ρ` prove localization and propagation for this explicit choice.

Every classical target label is fixed by spatial translations. Consequently `q.husimi w b hp hf hb` yields convergence of the Husimi expectation for **every bounded continuous test** to its value at `label β ρ γ t`, uniformly in \(|t|\le T\) as \(h\downarrow0\). This statement concerns observable laws. It does not assert convergence in Fock norm to a trajectory of coherent states.

## A finite physical measurement

In namespace `Readout`, `meter a ρ j h` is a bounded self-adjoint contraction on the neutral Hilbert space. It reads the \(j\)-th shear position in units of \(a\) with the prescribed \(\sqrt h\) scaling. On the reference curve `exact_reading` identifies its classical value with
\[
 Y(t)=a^{-1}\,\mathrm{Homogeneous.signal}(u,\gamma,j,t).
\]
The signal is the spatial mean of the metric paired with the shear basis tensor divided by its mean trace scale. `strong q w b hp j` gives uniform convergence of \(\|(K_h-Y(t))\Psi_h(t)\|\) to zero for the actual propagated state.

For a calibrated `hc : TorusAtlas.Homogeneous.Clock u j p ξ γ` with \(T<ξ\), the pointer separates times by at least \(v|t-t'|\) with \(v=\mathrm{initialSpeed}(u,j,p)/(2a)>0\). `measurement a ρ j h n` is one positive operator-valued measurement with \(n+1\) outcomes. `report` chooses the time in \([-T,T]\) whose pointer is nearest to \(2k/n-1\). This is a finite calibration table defined by compact minimization. It needs the known trajectory and window, independently of the unknown observation time.

For any unit input \(\Psi\), \(n>0\), and tolerance \(\eta>0\), `risk_bound` and `failure_bound` give
\[
 (v/2)^2\mathbb E[(\widehat t-t)^2]\le\|(K_h-Y(t))\Psi\|^2+1/n,
 \qquad
 (v\eta/2)^2\Pr(|\widehat t-t|\ge\eta)\le\|(K_h-Y(t))\Psi\|^2+1/n.
\]
`finite_clock` obtains a single resolution for any prescribed tolerance and failure target \(\delta>0\). By `reliable`, any \(n>0\) with \(1/n<(v\eta/2)^2\delta/2\) works for all sufficiently small \(h\) throughout the interval. `consistency` permits every diverging resolution schedule. `coherent_clock` specializes to the explicit launch and \(\lfloor1/h\rfloor+2\) outcomes.

The bound separates resolution from propagation error. The proof gives no numerical threshold for \(h\) from the qualitative barrier. Calibration assumes a known moving branch and measures elapsed log scale on its monotonic interval. Removal of clipping, evolution about a general inhomogeneous reference, and a proper-time interpretation lie outside this result.

## Verification order

The suffixes of `TorusMotionFlow` in dependency order are `Base`, `Segment`, `Cost`, `Path`, `Jet`, `Transport`, `Caps`, `Terms`, `Nine`, `Propagation`, `Readout`, `Measure`, and finally the root without a suffix. `Base` imports `TorusMotionBase`. `Measure` also uses `TorusGravitonSampleUniform`. Each module contains axiom audits and was checked separately with `lean -j2 --trust=0 -DwarningAsError=true`.
