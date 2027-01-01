# Uniform residual for the interacting vacuum

Import `TorusGravitonUniform` and open `ADM.Quantum.Osgood.Pair`.
For a fixed clock window `w : Window u a` and shear width `ρ`, let
\(K=\mathrm{siteFreq}(i)\), \(A_s=1+e^s+2e^{-s}\), and write
\(X_{nm}(t)\) for `vacuumEntries i (atPlanck β) ρ w h n m t`.

**`uniform_residual_on w ρ`** gives one \(C\ge0\) for every matched frame
\(β\), every \(0<h\le A_s^{-2}\), every site \(i\), all \(n,m<L\), and
every \(|t|\le a\). The derivative exists and satisfies

\[
\left|X'_{nm}(t)-
  \mathrm{rhs}\bigl(\mathrm{gain}(s,c,i),t,X(t),n,m\bigr)\right|
 \le C e^{2K}L^2 h^{1/16}.
\]

The evolution is the full nonlinear vacuum path. The cutoff only selects
the entries being estimated. In particular, the right side of the hierarchy
still reads the neighboring entries at occupation \(L\) when needed.

- `uniform_residual_sq w ρ hm` gives this bound eventually as \(h\downarrow0\),
  with the site, occupation and time quantifiers inside the same neighborhood.
- `uniform_residual w ρ hm` gives the coarser \(C e^{CK}L^8 h^{1/16}\) form
  by increasing the constant.

## Proof

1. `TorusGravitonUniformGrowth` uses \(K\ge1\), \(|k|_1\le3K\) and
   `width_range`. The inverse clipping radius to the quarter power costs at
   most \((2/a)^{1/4}e^K\). The rate contributes at most a constant times
   \(K^2\), and the multiplier to power \(9/4\) at most a constant times
   \(K^3\). The inequality \(K^5\le5!e^K\) gives the fixed exponent \(2K\).
2. `TorusGravitonUniformSymbol` uses the common constant from `increment`
   before selecting the site. The quartic weight involves the two traveling
   labels. Their erasure leaves the spectator cost invariant under updates
   to either label. The initial estimate and `energy_growth` bound the
   propagated energy by \(D h^{9/10}\) whenever \(\sqrt h A_s\le1\).
3. `TorusGravitonUniform` applies `unitEntry_deriv_bound` to `fockPath_deriv`
   and uses `price_bound` for the scaled expectation. Induction gives
   \(\mathrm{rise}(n,k)^2\le k!L^k\) for \(n<L\), hence
   \(\mathrm{unitCost}(n,m)\le22L^2\).

For varying sites and cutoffs the bound tends to zero whenever
\(e^{2K}L^2 h^{1/16}\to0\). An estimate on the accumulated solution error
would also require control of the hierarchy's evolution.
