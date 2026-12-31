# Commuting readings that move under translation

All results are in `ADM.Slice.Shift`. The input is a bounded continuous real function on the entire line. A geometric application must supply such a function, including an extension if its original history is defined only on a proper interval.

## Translation and the generator

`SliceShiftBase` specializes the existing `Gowdy.History.shift` to \(H=L^2(\mathbb R,dr;\mathbb C)\). The complex linear isometric equivalence `U t` acts by \((U_t\psi)(r)=\psi(r-t)\) almost everywhere. `U_zero`, `U_add` and `U_joint` give the group law and joint strong continuity. `unitary t` is the same map as a bounded operator. Its adjoint is `unitary (-t)`.

For \(s\ne t\), a unit vector supported on \([0,|s-t|/2]\) has orthogonal translates at \(s,t\). Thus `unitary_separation` gives \(\|U_s-U_t\|\ge\sqrt2\), enough to prove operator-norm discontinuity everywhere. `SliceShiftSlope` gives a fixed example outside the generator domain. The unit pulse on \([0,1]\) satisfies \(\|U_t\psi-\psi\|^2\ge t/2\) for \(0<t\le1\). Its difference quotient has no norm limit at zero. `no_bounded_generator` rules out a bounded operator differentiating the group on every vector.

## Multipliers and measurements

`SliceShiftMultiplier` uses the existing real-line multiplication construction in `TorusSharpDiagonal`. `multiplier` is a unital complex algebra homomorphism from bounded continuous functions. `multiplier_adjoint` implements conjugation, and `multiplier_isometry` gives the exact sup norm by testing on localized unit vectors.

`SliceShift` defines `meter f hf hb` for `hf : Continuous f` and `hb : ∃ C : ℝ, ∀ r, |f r| ≤ C`. Theorems `meter_selfAdjoint`, `view_eq` and `view_commute` give self-adjointness, covariance and commutativity even across distinct times and symbols. In formulas,

\[
  Y_f(t)= U_{-t}M_fU_t=M_{r\mapsto f(r+t)},\qquad
  [Y_f(t),Y_g(s)]=0 .
\]

`view_eq_iff` detects equality pointwise on the whole line, and `view_ne_meter` only needs a single \(r\) at which \(f(r+t)\ne f(r)\). All these identities hold on the entire Hilbert space.

`SliceShiftPacket` chooses a single sequence of unit vectors `packet n` supported on \([0,1/(n+1)]\), independent of the symbol. `packet_uniform` and `meter_uniform` show that for every compact \(K\), every bounded continuous \(f\), and every \(\epsilon>0\), all sufficiently large \(n\) satisfy, simultaneously for \(t\in K\),

\[
 \|(Y_f(t)-f(t)I)\psi_n\|
 = \|(M_f-f(t)I)U_t\psi_n\| \le \epsilon .
\]

This is a uniform root-mean-square error estimate. It uses continuity on a compact neighborhood of the time window and no derivative of the symbol. The model demonstrates compatibility of moving commuting readings with a strongly continuous translation group. It takes the history and the translation action as inputs. It does not derive a gravitational Hamiltonian or an internal clock from the constraints.
