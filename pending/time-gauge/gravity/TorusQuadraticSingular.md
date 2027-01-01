# Singular local limits of the nonlinear matched vacuum

Import `TorusQuadraticSingular`. All results here are in `ADM.Quantum.Osgood.Quadratic.Singular`. The physical Hilbert space is the full zero-translation-charge Fock subspace, with both traveling waves at each site and all five homogeneous oscillators. For a fixed chart window `w : Window u a`, write

    α_t(P) = transport s c A 0 t P,   |t| ≤ a,   Supported A P.

The independent finite graph comparison gives strong convergence to this action from the nonlinear theory for each fixed supported P, and `Quadratic.agree` gives consistency across choices of A.

## A signed witness separates every pair of times

Take the site iₙ = `Pair.Escape.high n` at lattice momentum (n+1,0,0), first polarization. Let

    Dₙ = ∑_{j<n} |j,j⟩⟨j+1,j+1|

at iₙ, with identity on the remaining modes. These are norm-bounded by one. Both Dₙ and Dₙ† have singleton support in the precise sense of the local algebra (`probe_bound`, `probe_local`). They commute eventually with each fixed supported operation, also after simultaneous transport (`probe_central`, `probe_transport_central`). The actual signed result is

    α_t(Dₙ) x → −tanh(t) x

for every fixed neutral x, uniformly over the time window (`probe_uniform`, `probe_strong`). This is a strong operator statement. It uses a contraction that need not be self-adjoint. Its real quadrature has the corresponding expectation limit.

The proof first uses the fixed-site nonlinear pair estimate on the vacuum, then passes to the independent oscillator evolution. With the exact squeeze parameter zᵢ(t) = `Pair.v (Pair.gain s c i) t`, the vacuum defect about zᵢ(t) is bounded by |zᵢ(t)|^(n+1) (`down_defect`). The error from replacing zᵢₙ(t) by −tanh(t) is at most 2/(|(-4/c) exp(−s)| n) for n>0, and the squeeze moduli are uniformly below one at high frequencies (`probe_defect`, `Pair.tight`). To pass to arbitrary x, move each creation of a spectator occupation through an ambient extension using the contractive slot matrix units. This costs no norm and only requires a bound on the extension on neutral vectors. Approximate x by finite sums of neutral kets and apply this to the centered contraction (`Vacates.transfer`).

`intertwiner_defect` proves that for any bounded R,

    (R α_t(Dₙ) − α'_{t'}(Dₙ) R) x → (tanh(t') − tanh(t)) R x.

Thus at distinct times even eventual exact intertwining just on Dₙ forces R = 0. In particular the two local representations are disjoint (`probe_disjoint`, `disjoint`, `disjoint_initial`). The charts may differ. A common norm error budget ε on this sequence must satisfy |tanh(t') − tanh(t)| ‖R‖ ≤ ε (`intertwiner_price`). Equal times and differing charts are not separated by this argument.

## Direct tests on normal states

The two-slot empty event at a single site has limiting vacuum probability 1−|zᵢ(t)|² (`single_limit`, `transport_empty`). As n increases this tends to 1−tanh²(t) (`high_limit`). The probability tends to one in every ordinary Fock occupation distribution, since each finite occupation eventually misses the chosen site. `no_diagonal` rules out such a distribution already for sitewise limits, even along any filter with times bounded away from zero in the window. `transport_no_diagonal` and `no_mixture` apply directly to the limiting dynamics.

A stronger witness is the projection Eₙ = `clear (band n)` where the window consists of the n sites iₙ through i₂ₙ₋₁. Both signed occupations must be zero on that window; no conditions apply outside it. Eₙ is a supported self-adjoint projection and a finite letter. Eₙ tends strongly to I, whereas α_t(Eₙ) tends strongly to zero at every nonzero t, uniformly on closed portions of the window away from zero (`band_strong`, `transport_small`, `transport_zero`). The proof counts mutually disjoint possible input sets that can feed the all-empty event under one downward shift. It uses no independence among output sites. Consequently no nonzero normal subprobability is dominated even on these tests (`no_normal_part`, `no_mixed_part`). The gap in event probabilities against any fixed normalized Fock mixture tends to one (`maximal_gap`). The mixture theorems use arbitrary families of Fock columns Yᵢ with summable squared norms, i.e. the weights are absorbed in the columns. The diagonal theorems directly cover arbitrary summable occupation laws.

## Order of limits

`evolved_probe` and `evolved_small` state the corresponding estimates directly for the actual clipped nonlinear propagator on each fixed input, uniformly in matched frames and the indicated time interval. First choose n sufficiently large, then take ℏ sufficiently small for that n. There is no bound for an unrestricted simultaneous increase n(ℏ), and no operator-norm limit to a scalar. In particular the unitary evolutions at positive ℏ remain on Fock space. Disjointness concerns the limiting representations of the same fixed local tests.
