# A neutral Gowdy clock and the gravitational energy of the missing momentum

`GowdyBeam.lean` imports the full proof. The namespace is `ADM.Gowdy.Beam`.
For any prescribed charge per radian \(q>0\), `prescribed` gives a concrete
`Link q (Real.sqrt (2*q))`. The same normalized vectors provide all the
limits below. The only external project imports are `GowdyDefect`,
`GowdyProbe` and `GowdyPhysicalRestricted`.

## What can actually be read

Take the positive-area interval \(0<a<b\). Jointly measure two commuting
observables on the physical Hilbert space.

* \(U\) is the renormalized accumulated change of the spatial mean of
  \(\gamma\), restricted to frequencies \(k\ge2\). The detector keeps
  every higher harmonic. It requires no knowledge of which harmonic carries
  the compensation.
* \(V\) is the signed spatial mean flux of the fundamental. Its projector
  is independent of the time endpoints and is conserved under the exact
  Gowdy evolution.

Use \(U/V\) as the reading and count \(V\le0\) as failure. For every
\(\epsilon>0\), `elapsed` proves

\[
 \Pr\{V\le0\ \text{or}\ |U/V-(b-a)|\ge\epsilon\}\longrightarrow0.
\]

This is **one joint observation** in a sequence of preparations, without
a repeated-trial limit. The ratio uses neither \(q\), the endpoint areas,
the excitation frequency nor \(h\). `trial_bound` bounds its failure probability by

\[
 \frac{2\left(\mathbb E[(hU-Lq)^2]+(\epsilon+L)^2
                \mathbb E[(hV-q)^2]\right)}{(\epsilon q)^2},
 \qquad L=b-a .
\]

`offset_stable` allows a deterministic shift \(U+d(h)\) with \(h\,d(h)\to0\).
This includes any fixed finite offset in the unscaled reading. No conclusion
is drawn for a shift of order \(1/h\).

The measured quantity is **elapsed orbit area**. The time-dependent
Hamiltonian and the integrated detector refer to the specified interval.
The measurement needs access to that physical integration and frequency
resolution. The proof supplies compatible spectral projectors and a
calibration rule. It does not construct a detector interaction or provide
a single interval-independent measurement of both absolute endpoints on
a final vector.

## Exact preparation and orbit

Set \(A=\sqrt{2q}\), \(T=2\pi\), \(R=1/\sqrt h\), \(r=\sqrt\pi\,A R\)
and \(K=2+\lfloor h^{-1/16}\rfloor\). At area one the nonzero classical
harmonics have initial data

\[
 \phi_1=A\sin x,\quad p_1=A\cos x,\qquad
 \phi_K=(A/K)\sin Kx,\quad p_K=-A\cos Kx,\qquad p=t\partial_t\phi.
\]

These are exactly `Defect.low` and `Defect.high`, including the
relative phase. Their sum is a curved periodic vacuum solution after
reconstructing \(\gamma\). The two charges are \(Tq,-Tq\). In canonical
cosine/sine oscillator coordinates the displacement at an occupied site is

\[
 z(k,d)=\left(0,\ d r/\sqrt k,\ r/\sqrt k,\ r/(2k\sqrt k)\right),
 \qquad (k,d)=(1,+1),(K,-1).
\]

The last entry comes from the momentum of \(\sqrt t\,\phi\). The normalization
uses \(\int_0^{2\pi}\sin^2(kx)\,dx=\pi\). All other paired sites start in
the oscillator vacuum. The coherent product is integrated over the full
circle of translations, then normalized. The resulting `initial A h`
belongs to the unbounded operator's original test domain. `ψ A h t` uses
the existing `Physical.evolve Fock.origin t` and lives in `Physical.fixed`
at every positive area.

The normalization is substantive. Before integration the overlap phase is
\(r^2(\sin(K\theta)/K-\sin\theta)\). Balanced momentum cancels the linear
term. `guaranteed` proves that for all sufficiently small positive \(h\),
the squared norm of the **unnormalized integral** is at least
\(T e^{-2}/(2rK)\). The fallback to the vacuum in the total definition
`prepared` never occurs there. `precision` controls division by that norm.
The chosen growth rate is sufficient. It is not claimed optimal.

For every area and every pair of Weyl probes, `centered` compares the
evolved quantum characteristic function to the average over **one common
spatial translation** of the corresponding exact classical solutions.
The probes are scaled by \(\sqrt{h k}\) at each occupied site, retaining
the moving site's energy-scale information. The estimate tends to zero
even though the reference function itself varies with \(K\). This is a
characteristic-function statement about the two occupied harmonics.

## The metric and the energy cost

The measurement `law` is exactly `Operator.Spectrum.measurement` of the
full self-adjoint accumulated `metricMean` with reference area 1. Let \(Z\)
be its outcome and \(\Delta G=(\int G(b,x)dx-\int G(a,x)dx)/T\). For
any two positive endpoints, including reversed order, `moving_metric` and
`limiting_metric` give

\[
 \begin{aligned}
 \mathbb E\big[(hZ-\Delta\gamma_K)^2\big]&\to0,\\
 \mathbb E\big[(hZ-\Delta G_\infty)^2\big]&\to0,\\
 \Delta G_\infty &= \Delta G_{\rm low}+(b-a)q .
 \end{aligned}
\]

Here \(G_\infty=G_{\rm low}+q(t-x)\). The isolated charged low solution
has a monodromy. Its mean *difference* is used as a comparison on a
fundamental interval. The combined finite metrics and the limiting metric
are periodic. `primitive_dx` and `combined_dx` integrate the single-site
energy and the mixed term, proving exact equality `ideal_vacuum` to the
finite nonlinear metric change. The mixed term is a spatial derivative
with zero integral. No stress term is supplied to the quantum readout.

The operator proof retains the complete displaced vacuum vector and the
two first-excitation remainders (`expansion`). The integrated per-oscillator
counterterm is \(k(b-a)/2+(1/a-1/b)/(16k)\). There are two oscillators
at each positive frequency. The finite vacuum expectation after both
subtractions can be nonzero, and the spectral floor can differ from it.
Neither is set to zero in the calculation. `selected_vacuum` bounds the
whole remaining vacuum vector uniformly over all masks by unconditional
summability. `selected_residual` shows the norm error vanishes after scaling
by \(h\), even after normalizing the translation projection. This gives a
controlled leading-order limit and does not select a preferred finite
Casimir subtraction.

`selected_diagonal` puts the full operator and every frequency restriction
on a single balanced eigenbasis for \(a<b\). `full_projection` identifies
its unmasked PVM with the pre-existing one. Let \(M_S\) be the spectral
value in mask \(S\). `shell_risk` proves \(hM_S\to(b-a)q\) in mean square
for any moving masks eventually containing the high site and excluding
the low one. `inactive_risk` gives zero in the same scaling for arbitrary
masks missing both. `highpass` includes cutoffs tending to infinity below
the compensating harmonic. These statements include the zero-point and
pair terms of the unoccupied modes.

The charge observable is derived separately. For a balanced occupation
outcome \(z\), let \(c_i\) be its signed circular occupation difference at
site \(i\), with \(k=i+1\). The spatial-mean flux reading is
\(V_i=-k c_i/T\) with our active-rotation convention. `charge_finite`
bounds its second moment about the coherent center by differentiating
finite Bessel inequalities at zero rotation angle. This avoids assuming
any generator domain. `low_signed` and `high_signed` prove \(hV_0\to q\),
\(hV_{K-1}\to-q\) in mean square even for a varying observation area.
`supported` and `exact_opposition` give exact cancellation on every outcome
with nonzero amplitude. `charge_conserved` proves the entire marginal law
is invariant under physical evolution.

For every balanced outcome, independently of the preparations, `tail_minimum`
gives the inequality

\[
 U-U_{\rm floor}\ \ge\ (b-a)|V_0| .
\]

It follows from the exact frequency bound for each integrated positive form,
the circular occupation count, and total momentum zero. The floor is the
value at the empty string of the diagonalizing basis. `sharp` shows the
nonnegative difference times \(h\) tends to zero in mean square on our
packets. Thus the higher frequencies pay the minimum compulsory cost at
leading order. `joint_born`, `rectangles` and the two marginal theorems
construct the actual joint measurement used above.

## Direction of the defect

Two bounded physical effects per harmonic provide a complementary local
test on the propagated state. Each uses the compression of
\((1-W)^*(1-W)/4\) to the translation-fixed subspace. Using
\(d=\pm1\), the Weyl direction
\((-1,-1/(2kt),0,d)\sqrt{hk}/K\) tests a null derivative. The scaled
click probability is \(2K^2/\pi\) times the unscaled one. `high_response`
gives \((1-d)q\). Their half sum and half difference give energy and
flux independently. The inferred tensor has time and space diagonal
entries equal to the energy divided by \(2t\), mixed entries given by the
flux divided by \(2t\), and zero entries along the Killing directions.
`measurable_stress` and `tested` show agreement with

\[
 G_{ij}(g_\infty)=\frac{q}{2t}(dt-dx)_i(dt-dx)_j
\]

and with the spatially tested weak limit of the metric-derivative products
`Defect.source` of the actual vacuum sequence. This sign is inferred from
the two measured contrasts. It is not imposed by replacing flux with minus
the energy.

These local contrasts are **ensemble** statements at known area, with a
frequency-resolved detector, as distinct from the single joint reading of
the accumulated operator. They do not define an instantaneous total-energy
operator. The result concerns the inhomogeneous paired sector of the
reduced, polarized Gowdy model. The homogeneous mode is absent. No freely
added matter, nonlinear quantization of the full Einstein tensor, or
derivation of the areal parameter from unrestricted gravity is assumed.

## Verification

The 42 modules under the `GowdyBeam` prefix were checked incrementally
with Lean 4.24.0 using `-j2 --trust=0 -DwarningAsError=true`. The local
audit followed the root import closure, checked freshness of all 42
compiled modules, and inspected all 113 printed axiom lists. Only
`propext`, `Classical.choice` and `Quot.sound` appeared.
