# A positive quadratic probe separates two bracket tests

Import `SplitEnergyTransfer`. The abstract results are in `ADM.SplitWick.Energy` and the ADM specialization is in `ADM.Split.W`.

For every nonzero smooth lapse f the first divided bracket with one auxiliary observable agrees exactly with the lattice Poisson prediction. Taking the divided bracket with the same normal again sends its vacuum entry to positive infinity. The classical Poisson prediction is zero on the vacuum on every grid and in the continuum. The number probe is an additional observable, outside the ADM constraints. This failure leaves the three constraint pairs in `W.brackets` intact.

## Which test fails

Write H for the polynomial normal, Ω for the vacuum and N for

    (1/2) avg ∑ᵢ (Qᵢ² + Pᵢ²).

Here i runs over all nine raw canonical slots. Each square is Wick ordered. The average is over sites. `W.number_grid` and `W.number_action` prove equality of the resulting grid operator with the partial Fock number on all activated Fourier modes. The discrete Hartley column identity eliminates the off-diagonal products. With mode scale √(1/2), the sum of the two half squares acts as X times its partial derivative. At each fixed polynomial the grid number is eventually exactly the full algebraic number, as proved by `W.number_stabilizes`. The form of N therefore has genuine vector columns.

Write L(X,Y) = (XY − YX)/i. The two double contractions of the Q and P terms cancel in the first bracket against any lattice word, including words with repeated slots. `W.number_exact` proves this for every grid polynomial. In particular `W.rotation_quantum` identifies L(H,N) at every cutoff with the grid quantization of the fixed differential expression R = {H,N}. Thus `W.pair_failure` gives two fixed expressions H and R. Both individual sequences converge as forms. Their divided commutator has no finite vacuum limit. The first failing step is the outer bracket in L(H,L(H,N)).

For the ordinary commutator the exact identity is

    ⟨Ω, [A,[A,N]] Ω⟩ = −2 ⟨AΩ, N AΩ⟩.

The two factors of 1/i change the sign. The classical calculation uses a separate argument. Every nonzero word in the normal contains at least two slots. The outer Poisson bracket deletes just one of these, so every surviving Wick word has zero vacuum entry. `W.normal_model_vacuum` allows any inner tree. `W.model_action` uses equality of the classical real polynomials to identify the Wick model with the independently expanded expression, with no assumption of exact quantum brackets.

## What changing regulators can do

For any symmetric polynomial endomorphisms Aⱼ with the same limiting matrix elements as H, `W.rotation_obstruction` proves that L(Aⱼ,Nⱼ) still converges to the form of R and the next divided commutator still diverges on Ω. This uses the actual grid number Nⱼ. It leaves open changing the number probe in ways that lose control of its action on fixed states, or regulating R independently of the first commutator.

More generally, `Energy.excited_escape` applies to nonnegative diagonal costs eventually at least one on each fixed nonvacuum occupation. No common entry time is required. Retaining the visible occupations gives the same fixed test limits and a squared norm bounded by the cost plus the vacuum contribution. That vacuum contribution converges. The obstruction also works with arbitrary exhausting finite mode sets, the full algebraic number and even the fixed projection off Ω.

For every nonzero polynomial input, `W.normal_divergence` proves divergence of the image norm, normalized variance and diagonal square. `W.normal_no_vector` rules out weak and strong limits along every cofinal subsequence in any inner-product preserving realization. These conclusions concern fixed inputs and specify no rate. Moving inputs require separate estimates.
