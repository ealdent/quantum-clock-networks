# Sampled ADM normals on a stronger Hilbert space

Fix any `HJ.Oscillation.Sampling μ`. Its only data are a map into smooth
configurations and membership of every sampled polynomial in complex L².
No measurable structure on the configuration set or measurable sampler
is required. This assumption on *all* polynomial tests is strong. In
particular `InvariantVolumeGraphExact` proves essential boundedness of
each fixed polynomial.

## The input and the output

For a polynomial wave p, put

    ‖j p‖² = ∫ energy(q(ω),p) dμ(ω).

At each configuration the energy is the squared amplitude plus the sum
over field components and subsets of the three spatial coordinates of
the double torus mean of |∂ᵧ,S Kₚ(x,y)|². Here K is the regular mixed
second variation. The empty subset includes K itself. No coincident
evaluation or action of a normal enters this definition. The same space
works for all interactions, cosmological constants, smooth lapses and
fixed displacements.

* `KernelNormMeasurable` recovers local fields by shrinking smooth spatial
  windows. Evaluation on a countable dense set determines a continuous
  field measurably. This gives measurability of displaced spatial averages
  even though they need not be polynomial waves.
* `KernelNormSample` integrates the polynomial energy and uses a polynomial
  bound for the configuration weight. `KernelNormPolar` and
  `KernelNormCompletion` construct the complex inner product by polarization
  and take the separated completion. `KernelNorm.embed_null` identifies the
  null space as waves whose value and entire regular kernel vanish almost
  surely on one common full-measure set. `dense` proves density of the tests.
* For J the map forgetting derivative data and A(d) the point-split
  normal, `KernelNorm.graph` gives on the **entire** completion

      ‖Jx‖²₂ + ‖A(d)x‖²₂ ≤ C(s,u,Λ,N) ‖x‖².

  The factor is independent of the wave and the displacement.
  `normal_embed` identifies A(0)j p with the original sampled H p.
  `KernelNormOutput` proves strong continuity on tests by dominated
  convergence. `strong_limit` allows simultaneous convergence of input
  and displacement with no relative rate condition.

## Operator norm

`KernelNormUniform` proves a uniform modulus for point evaluation on
the spatial trace unit ball. The supremum of 2f(x) − mass(f) is finite
by the point estimate and translation invariant. A near maximizer at
zero remains near maximal nearby. Applying the two supremum inequalities
to f ± c g and optimizing c bounds |g(x) − g(0)|² by an arbitrarily small
multiple of mass(g), simultaneously for all g.

`KernelNormMotion` translates the integration variable and uses symmetry
of K to keep the kinetic coefficients fixed while moving the second
kernel argument. The potential cancels. Cauchy–Schwarz and the preceding
modulus give a neighborhood independent of every model parameter.
In `KernelNormOperator`, `KernelNorm.op_motion` gives, for every r > 0
and sufficiently small t, uniformly in e,

    ‖A(e−t) − A(e)‖op ≤ √(r C(s,u,Λ,N)).

Thus `operator_limit` is convergence in operator norm from the strong
completion to sampled L². No quantitative rate is inferred.

## Why the two spaces matter

`KernelNormVertical` treats any nonzero sampler supported almost surely
at total volume c. Examples include sampling a single smooth configuration
with a finite nonzero measure. At unit lapse, (V−c)²p has zero sampled value, while
its sampled normal is (3/4)c times the sampled p, by the exact double
commutator. Since c > 0, every sampled polynomial has such a lift
(`vertical_lift`). For any nonzero real lapse N, the simpler input
(V−c)V[N] gives the nonvanishing output (3/4)V[N²]. Hence even an
arbitrary function of Jx cannot in general reproduce A(0)x (`no_factor`).

The result gives bounded maps between different Hilbert spaces. It
does not imply closability on the original sampled L², a self-adjoint
constraint, a physical inner product, or unitary time evolution.
