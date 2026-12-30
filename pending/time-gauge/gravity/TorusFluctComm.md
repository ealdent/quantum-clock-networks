# Weighted first derivative bound for the commutator

Import `TorusFluctComm` and open `ADM.Quantum.Osgood`. The two entry points are
`Fluct.finite_comm` and `Fluct.tower_comm`. The latter takes the embedding and
ambient vector as its final arguments.

```lean
exact Fluct.tower_comm (F := F) (G := G) (C := C) hh hW hV hWV hc e x
```

For finite `κ`, let `F G : Symbol2 κ`, `C : Probe κ`, and `h > 0`. The weights
`W V : κ → ℝ` are nonnegative and satisfy `1 ≤ W i * V i`. Write
\(D_i F(z) = (F.\mathrm{grad}\ i).\mathrm{val}\ z\). The pointwise hypothesis is

\[
  \sum_i \bigl(W_i |D_i F(z)|^2 + V_i |D_i G(z)|^2\bigr)
  \le h\, C(z).
\]

Here `C.value` is real, and this hypothesis implies its nonnegativity. For any
embedding `e : κ ↪ ι`, write \(A_e\) for the anti-Wick operator of the extended
symbol \(A\). For every \(x\in\mathrm{Fock}(ι)\) the result is

\[
  \left|\operatorname{Re}\left\langle x,
    \frac{\mathrm i}{h}(F_eG_e-G_eF_e)x\right\rangle\right|
  \le \operatorname{Re}\langle x,C_e x\rangle .
\]

The finite version uses the original three operators. Neither estimate requires
a normalized vector. The ambient type needs only `DecidableEq`.

## Proof

1. Subtract `ground_pair` from `gauss_sum` in each order. The terms with
   first occupation multiset zero vanish. The two raw products cancel by
   `rawProduct_comm`.
2. For a surviving row choose any occupied mode \(i\). Let \(a,b\) be the
   moduli of the two row coefficients. The antisymmetric overlap has norm
   at most \(2ab\), bounded by \(W_i a^2+V_i b^2\). The occupation count of
   \(i\) is at least one and the other summands are nonnegative.
3. Sum the exact singleton identities `first_sum {i}` with the two weights.
   This gives the Gaussian mean of the pointwise gradient cost. Apply the
   hypothesis and the diagonal integral formula, then cancel \(h\).
4. Use `Spectator.forms` for the bracket and for the controlling probe to sum
   over complementary occupations. Entanglement with the other modes is allowed.

The bound has constant one, independent of the number of active modes. The
extended symbols depend on only finitely many ambient coordinates. Passing
to a limit of these operators requires separate convergence estimates.

In [TorusFluctLimits](TorusFluctLimits.lean), both operators converge
in norm. The reciprocal frequency weights make the bound independent
of the spatial cutoff. See [the physical clock](TorusFluctClock.md).
