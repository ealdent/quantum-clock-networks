# Regulator compatibility of the analytic ADM Hamiltonian

Import `LatticeCompatibility` and open `ADM.Quantum.LatticeChart`. For any
finite TT site sets `S ⊆ T`, the chart on `T` restricts to the chart on `S`
wherever both are defined. This includes the full nonlinear correction
and Hamiltonian. The two charts may use different base scales, radii,
Fourier series, and contraction bounds. They must use the same nonzero
branch `c`. Each `Chart` carries that assumption in `branch`.

## Lean interface

For `u : Chart S s c`, `v : Chart T t c`, `h : S ⊆ T` and `d : Input S`,
let `hu : Inside s u.t d` and `hv : Inside t v.t (embed h d)`.

| Term | Conclusion |
| --- | --- |
| `u.H_embed v h hu hv` | `u.H d = v.H (embed h d)` |
| `u.Z_embed v h hu hv` | `u.Z d = v.Z (embed h d)` as tensors |
| `u.H_germ_at v h hu hv` | `u.H =ᶠ[𝓝 d] v.H ∘ embed h` |
| `u.Z_germ_at v h hu hv` | `u.Z =ᶠ[𝓝 d] v.Z ∘ embed h` |
| `u.fderiv_embed v h hu hv` | The differential pulls back along `embed h`. |
| `u.iteratedFDeriv_embed v h hu hv n` | The order-`n` differential pulls back in all slots, including scale directions. |

At a common center, `u.H_germ w h` and `u.Z_germ w h` apply to any
`w : Chart T s c` without further hypotheses. The base point is `(s,0,0)`.
For two witnesses on the same regulator use `Chart.H_independent` and
`Chart.Z_independent`. The theorem `compatible_family s hc`, for
`hc : c ≠ 0`, chooses analytic chart representatives simultaneously for
all finite regulators and proves compatibility with every larger witness.

The embedding is continuous, linear and injective. It preserves the scale,
retains both quadratures on old sites and sets new ones to zero.
`embed_refl`, `embed_trans` and `inside_embed_iff` give identity,
composition and the exact pullback of an input box. The reconstruction
theorems `Chart.z_embed`, `Chart.q_embed`, `Chart.P_embed` and
`Chart.W_embed` include the restored ADM state. `Chart.liouville_embed`
also compares the full ADM one-form on an embedded variation.

## Why the solutions agree

1. In `LatticeCompatibilityUnique`, let `F` denote the projected constraint
   system, `L` its flat trace-divergence map and `Δ = X − Y`. Two corrections
   of cost at most `2M` can differ by as much as `4M`. To estimate that
   difference, factor the kinetic term by bilinearity with the metric fixed.
   Writing `P = B + X` and `Q = B + Y` gives
   `kin(P,P) − kin(Q,Q) = kin(P,Δ) + kin(Δ,Q)`.
   The two endpoint bounds, together with the linear flux difference, give
   `Window.secant`. For any Fourier cost bound `a` on `Δ`, the source
   `F(X) − F(Y) − LΔ` has bound `a/800`.
2. If the two systems agree, the linear source has that same bound.
   `free_inverse` gives a complementary solution of cost at most
   `400(a/800) = a/2`. Uniqueness of the trace-divergence problem on the
   TT complement (`cut_unique` at zero translation) identifies this
   solution with `Δ`. Repeated halving forces every spatial evaluation to
   vanish. This proves `Window.injective` without selecting a preferred
   Fourier representation.
3. In `LatticeCompatibilityFreeze`, fixing the parameter moves its angle
   into each Fourier phase and removes its frequency from the exponential
   weight. The cost can only decrease. `Window.compare` views both frozen
   solutions as constant families over ℝ. It uses the entire certificate
   of whichever chart has the larger `M`. Both corrections fit into that
   ball, so the preceding injectivity theorem applies when the core,
   scalar factor and seed momentum coincide.
4. `LatticeCompatibilityEmbed` shows that zero extension preserves the
   synthesized fields. In `LatticeCompatibility`, the box identities
   identify the common physical inputs. `Chart.Z_eq_of_fields` and
   `Chart.H_eq_of_fields` even apply to nonnested site sets with equal
   input scale and equal synthesized position and momentum fields. The
   Hamiltonian equality uses its exact scale-momentum formula. Openness
   and the chain rule then give the germ and mixed-derivative laws.

No zero-charge hypothesis is needed for this comparison of the projected
solutions. The separate vacuum criterion still requires the three residual
charges to vanish. The neighborhoods may shrink with the regulator. A
uniform infinite-mode domain and control of evolution in newly added mode
directions would require further estimates.
