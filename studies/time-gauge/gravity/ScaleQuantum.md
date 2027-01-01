# Finite Schrödinger evolution and a probability clock

Import `ScaleQuantum` and open `ADM.Quantum.ScaleQuantum`. The input is a
finite index type `ι` with `[Fintype ι] [DecidableEq ι]`, a table
`H : ℝ → ι → ι → ℂ` and a real constant `κ`. The time argument is real.
`State ι` abbreviates `EuclideanSpace ℂ ι`.

## Entry points

A proof `W : Window H J` consists of `IsOpen J`, `Convex ℝ J`, continuity
of each entry on J, and `∀ t ∈ J, ∀ i j, H t i j = conj (H t j i)`.
The result covers the entire interval, including unbounded intervals.
There is no bound on the norm of H over J and no requirement that
Hamiltonians at different times commute.

For local data, use the following hypotheses at time s.

```lean
hC : ∀ i j, ContDiffAt ℝ ∞ (fun t => H t i j) s
hH : ∀ᶠ t in 𝓝 s, ∀ i j, H t i j = conj (H t j i)
```

* `window_of_smooth hC hH` gives `∃ ε > 0, Window H (Ioo (s - ε) (s + ε))`.
  This interval works for every κ, starting time and initial state.
* `W.U κ t s` is the unitary map **from s to t**. If `hs : s ∈ J` and
  `ht : t ∈ J`, then `W.hasDerivAt κ hs ht x` gives the vector derivative,
  `W.coordinate κ hs ht x i` gives its ith component, and
  `W.schrodinger κ hs ht x i` gives
  \(i\partial_t (U(t,s)x)_i=\kappa\sum_j H_{ij}(t)(U(t,s)x)_j\).
* `W.cocycle κ hs ht hu x` gives \(U(u,t)U(t,s)x=U(u,s)x\).
  `W.solves_iff_U κ hs` characterizes every solution by its value at s.
  `W.U_agree` compares different windows or tables that agree on a subinterval.
* `W.clock hκ hs hpq hne`, for `hκ : κ ≠ 0`, `hpq : p ≠ q` and
  `hne : H s p q ≠ 0`, gives a unit vector x and a positive interval
  around s inside J where `fun t => probability p (W.U κ t s x)` is injective.
* `local_clock hC hH hκ hpq hne` supplies a common window and a unit vector
  in its physical kernel. Its p probability is 1/2 at s and injective on
  the entire returned window.

## The kernel and the observables

`constraint κ H J` is the complex-linear operator
\(i\partial_t-\kappa H(t)\) on histories differentiable at every time
in J. Histories are represented by zero extension outside J. No boundary
condition at the endpoints is imposed on the interior limits.
`mem_kernel_iff` proves the equivalence with `Solves`. The type
`W.Physical κ` is this kernel with its physical norm. `W.represents`
gives a unique physical representative for every unrestricted solution
on J. Equality of physical vectors is equality on J.

`W.eval κ ht` is a complex linear isometric equivalence onto the slice
space for each t in J. The inner product is the conserved complex
pairing \(\sum_i\overline{f_i(t)}g_i(t)\). The space is complete, and
on a nonempty interval its complex dimension is `Fintype.card ι`.
The identity value of `U` outside its time domain is an extension
convention. All evolution claims use times in J.

`W.observable κ ht A` pulls a slice operator A back to the kernel.
`W.heisenberg κ A t s` expresses the same prediction at source time s,
and `W.heisenberg_hasDerivAt` proves its commutator equation in operator
norm. The orthogonal coordinate projections `effect p` sum to the
identity. Their expectations equal `probability p x = ‖x p‖ ^ 2`,
which sum to one for unit inputs.

## The signal

For distinct p and q a basis input q has zero initial population slope.
`W.quadratic_transition` proves the two-sided limit
\[
 \lim_{t\to s}\frac{|(U(t,s)e_q)_p|^2}{(t-s)^2}
   = \kappa^2 |H_{pq}(s)|^2 .
\]
For the balanced preparation \((e_p+z e_q)/\sqrt{2}\) with unit phase z,
the initial p probability is 1/2. Its derivative is
\(d=\kappa\,\mathrm{Im}(zH_{pq}(s))\). The two choices 1 and i read
the imaginary and real parts respectively. `W.sensitive_iff` characterizes
when any unit input can give a nonzero first derivative at p.

`W.balanced_clock` selects one of those two inputs once, keeps the
projection fixed, and proves \(|P(u)-P(v)|\ge |d|\,|u-v|/2\) for all
pairs in a neighborhood of s. This is a local prediction for the
probability distribution. It does not assert global monotonicity or
exact time recovery from one random measurement.

## Proof and build order

1. `ScaleQuantumEquation` constructs the operator from entries and proves
   conservation and uniqueness by differentiating the complex pairing.
2. `ScaleQuantumExistence` scales the Picard bound with the input norm.
   Solutions with any starting point exist locally on a common interval.
   Uniqueness glues them across connected overlaps.
3. `ScaleQuantumPhysical` constructs the differential kernel and unitary evaluations.
4. `ScaleQuantumEvolution` constructs U and proves both time equations.
5. `ScaleQuantumRegularity` lifts column derivatives to operator norm.
   `W.joint_C1 κ` covers target time, source time and initial vector
   together. `W.joint_smoothAt` needs smooth entry germs at both endpoints.
6. `ScaleQuantumObservable` proves the observable and probability identities.
7. `ScaleQuantumClock` proves the two quadrature formulas and local separation.
8. `ScaleQuantum` gives the quadratic limit, first-order criterion and
   direct application theorem.

Each module uses ordinary imports and reports milestone axioms with
`#print axioms`. With the dependencies on `LEAN_PATH`, compile each in
the order above using `lean -j2 --trust=0 -DwarningAsError=true -o Name.olean Name.lean`.
