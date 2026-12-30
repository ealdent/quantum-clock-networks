# What local Hamiltonian data leave open

`TorusChoice.lean` imports the result in namespace `ADM.Quantum.TorusAtlas.Clip.Choice`. Fix an atlas window of radius \(a>0\), a frame \(b\) with \(\hbar=b.\mathrm{unit}^2>0\), a homogeneous width \(\rho>0\) and any one of the five shear indices \(i\).

## Two continuations of the same germ

Let \(s\) be the smooth real transition from 0 to 1 on \([0,1]\). Add the following function to the clipped Hamiltonian symbol, before anti-Wick quantization.

\[
 g_a(Q)=s(Q-2a)\,s(2a+3-Q),\qquad
 Q=(\sqrt{2}\,b.\mathrm{unit}/\rho)\,\Re z_i .
\]

The bump is nonnegative, bounded by one, supported on \([2a,2a+3]\) as a function of the raw physical shear, and equal to one at \(2a+1\). Its other coordinates are unrestricted. The interval and amplitude are choices of exterior continuation. Neither depends on \(\hbar\). Translation acts trivially on the homogeneous slot. Every finite section already contains it.

`agrees` proves equality as germs in label space around the encoding of each point of the full closed domain. `exterior_exact` proves equality to the actual reduced \(u.H\) on the smaller region with \(\|x\|,\|p\|\le a/4\), and `all_jets` gives equality of every iterated real Fréchet derivative in the strict interior. The larger saturated region has the same data as the original continuation. Neither construction asserts that clipping solves the classical equations outside the chart.

## The quantum discrepancy

`perturb` is the genuine operator on the neutral Fock space obtained by quantizing the bump. It is self-adjoint, positive and bounded by the identity. `alternative_quantized` and `sections_quantized` identify the new full and finite Hamiltonians with the anti-Wick quantizations of the modified symbols. `part_formula` displays the finite dependence explicitly. At every cutoff the new Hamiltonian is the original plus exactly the same bounded operator \(P\). Thus `same_error` gives equality of the finite-minus-continuum operator differences, `generator_limit` gives uniform norm convergence, and `flow_limit` gives convergence of the unitary propagators and their final-argument derivatives in operator norm on compact intervals.

Write \(|0\rangle\) for the vacuum and \(|1_i\rangle\) for one shear quantum, both in the neutral sector. With \(k=\sqrt{2\hbar}/\rho\), `perturb_matrix` reduces all four low entries by the one-coordinate marginal of the actual product Gaussian. In particular,

\[
  \Re P_{10} =
    \int_{\mathbb C} \Re z\;g_a(k\,\Re z)\,e^{-|z|^2}\,
       \frac{d^2z}{\pi}>0 .
\]

The integrand is nonnegative and strictly positive near \((2a+1)/k\). This proves `signal` for every admissible width and unit. A scalar offset cannot account for the off-diagonal change.

`perturb_small` and `response_tail` bound the four entries and the full vector images, respectively. For \(j,l\in\{0,1\}\),

\[
  |P_{jl}|\le T,\qquad \|P|j\rangle\|^2\le T,\qquad
  T=8e^{-a^2\rho^2/(2\hbar)} .
\]

The proof absorbs the two occupation polynomials into the Gaussian and integrates a dilated density. The vector bound uses \(0\le P\le1\). `tail_flat` proves \(T/\hbar^n\to0\) for all natural \(n\), at fixed \(a,\rho\). These are low-input estimates. They do not give decay of the full operator norm or a uniform estimate as \(\rho\) tends to zero.

## One preparation, one detector

Launch \((|1_i\rangle+\mathrm{i}|0\rangle)/\sqrt2\) at \(r\) and measure the projector onto \(|1_i\rangle\). Both probabilities start at \(1/2\). For \(c\ne0\), `nonunique` and `sections_gap` give the same nonzero change in derivative in the continuum and at every cutoff,

\[
 \Delta p'(r) = -\frac{4}{c\hbar}\,\Re P_{10}.
\]

`gap_flat` proves that this slope difference also tends to zero faster than every power of \(\hbar\) at fixed \(a,\rho,c\). `common_separation` gives one \(\delta>0\) such that the continuum and all sufficiently large finite cutoffs satisfy

\[
  |\Delta p(t)|\ge \tfrac12 |\Delta p'(r)|\,|t-r|
   \quad (|t-r|\le\delta).
\]

This interval and the slope can depend on the fixed physical parameters. The result distinguishes two bounded continuations after the same quantization and with the same local classical data. It supplies neither an experimental resolution estimate nor a rule for selecting the exterior symbol. In particular, it does not assert that two different continuations both satisfy an extra global prescription fixing that symbol.
