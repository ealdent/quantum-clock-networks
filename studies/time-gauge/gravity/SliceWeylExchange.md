# Exact exchange of radiative Weyl pulses

Import `SliceWeylExchange` and open `ADM.Slice.Tidal.Fock.Pulse`. For square-summable profiles \(a,b\) vanishing in the zero spatial mode, write \(A,B\) for the radiation fields on the common finite-particle core and \(U_a(r),U_b(t)\) for the bounded unitaries constructed in `SliceWeylPulseUnitary`.

## Central sign and domain

`exchange ha h0 hb g0 hc r t` takes \(AB-BA=dI\) on the core. On the **full** radiative Hilbert space it proves
\[
 U_a(r)U_b(t)=e^{-rt d}U_b(t)U_a(r).
\]
`exchange_sum` instead takes a convergent sum for \(d=\sum_k(\overline{a_k}b_k-\overline{b_k}a_k)\). `exchange_overlap` computes it directly as \(2i\operatorname{Im}\sum_k\overline{a_k}b_k\). The minus sign comes from the two factors of \(i\) in the positive-exponent pulses.

The abstract result `Exchange.ordered` only needs density, symmetry of \(A\), and strong core series for the two directions \(z,\bar z\) of \(A\) and the single direction \(w\) of \(B\). Indeed,
\[
 AB^{n+1}=B^{n+1}A+(n+1)dB^n
\]
gives \(\langle A x,e^{wB}y\rangle=\langle x,e^{wB}(A+wdI)y\rangle\) by shifting the scalar series. Iterate this identity on core inputs. Transfer the first pulse to the first slot with the conjugate series, then use the absolutely convergent **scalar** Cauchy product for the shifted powers. The resulting factor is \(e^{zwd}\). Boundedness and density extend the matrix-element identity. This proof never applies an unbounded field to a pulse output or assumes the pulse preserves the finite-particle core.

## What the bounded tests recover

* `exchange_state` gives exactly \(|e^{-rt d}-1|\,\|x\|\) for the commutator norm on every vector. `exchange_norm` gives \(|e^{-rt d}-1|\) in operator norm.
* `exchange_iff` records the phase ambiguity of any single amplitude pair. At fixed \(r\ne0\), `exchange_frequent_iff` identifies commutation for arbitrarily small nonzero \(t\) with commutation of the core fields. `exchange_all_iff` identifies commutation at all amplitudes with reality of the overlap.
* If \(d\ne0\), `exchange_near` gives noncommutation for every sufficiently small nonzero second amplitude. `exchange_saturates` gives anticommutation and commutator norm two at \(t=-\pi/(r\operatorname{Im} d)\).
* As both nonzero amplitudes vanish, the commutator divided by \(rt\) converges strongly to \(-dI\), with operator norms tending to \(|d|\) (`exchange_strong_slope`, `exchange_norm_slope`). For the four-pulse loop \(U_a(r)U_b(t)U_a(-r)U_b(-t)=e^{-rtd}I\), subtracting the identity and dividing by \(rt\) yields **operator-norm** convergence to \(-dI\) whenever \(rt\to0\) through nonzero values (`exchange_loop`, `exchange_loop_slope`).

These statements concern the full free radiative pulses. No claim about a finite particle cutoff, an encoding, or nonlinear propagation enters the exchange proof.
