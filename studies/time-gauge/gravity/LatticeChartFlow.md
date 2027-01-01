# Local Hamiltonian evolution in the finite TT chart

Import `LatticeChartFlow` and open `ADM.Quantum.LatticeChart`. Fix a finite set \(S\) of wave and polarization sites. An `Input S` is \(d=(s,x,p)\), where \(s=\log a\) and each site has a sine and a cosine coordinate in both \(x\) and \(p\).

**Result.** A smooth local Hamiltonian invariant under spatial translations gives a locally unique smooth trajectory through every sufficiently nearby input, on a common two-sided interval of elapsed log scale. All three residual translation charges are exactly constant. A reconstruction that obeys the nonlinear vacuum constraints at every nearby neutral input therefore obeys them throughout every such neutral trajectory.

## Applying the result

Choose a center \(d_0\), for example \((s_0,0,0)\). The two hypotheses on \(H\) are

```lean
hH : ∀ᶠ d in 𝓝 d₀, ContDiffAt ℝ ∞ H d
hi : ∀ᶠ d in 𝓝 d₀, ∀ᶠ u in 𝓝 (0 : Point), H (action u d) = H d
```

If invariance is known for \(d,\mathrm{action}(u,d)\in U\), use `invariant_germ_of_neighborhood (H := H) hU hiU` with `hU : U ∈ 𝓝 d₀` and `hiU : ∀ d ∈ U, ∀ u, action u d ∈ U → H (action u d) = H d`. The set \(U\) need not be preserved by translations.

* `exists_canonicalFlow κ hH hi hP` takes any `hP : ∀ᶠ d in 𝓝 d₀, P d`. For example, use \(P(d) := d\in U\) to keep the solutions inside a specified chart. It gives \(\varepsilon>0\) and, for every sufficiently nearby \(d\), a path \(\gamma\) with `e : CanonicalEvolution κ H P d ε γ`.
* `exists_neutral_canonicalFlow κ hH hi hP` instead takes `hP : ∀ᶠ d in 𝓝 d₀, moment d = 0 → P d` and requires neutrality only at the initial datum.
* `exists_vacuum_canonicalFlow κ hH hi hv` specializes the second form to `H d = ham c d (Z d)` with the full momentum correction \(Z\), and `hv : ∀ᶠ d in 𝓝 d₀, moment d = 0 → LatticeExact.Vacuum c (z d) (w d)`. Here \(z,w\) are the reconstructed configuration and state. For `ht : t ∈ Set.Ioo (d.1-ε) (d.1+ε)`, `(e.admissible t ht).energy` and `(e.admissible t ht).divergence` give the pointwise constraints. The fields `normal` and `shift` give the smeared constraints.

The interval uses **absolute** log scale \(t\). With \(s=d.1\), `e.initial` gives \(\gamma(s)=d\), `e.scale t ht` gives \(\gamma(t).1=t\), and `e.equations t ht i b` gives

\[
 \dot x_{ib}=\kappa\,\partial_{p_{ib}}H,\qquad
 \dot p_{ib}=-\kappa\,\partial_{x_{ib}}H .
\]

The partial derivatives are Fréchet derivatives evaluated on the individual unit coordinate vectors. `canonicalField_pair` verifies \(\Omega(X_{\kappa H},(y,q))=\kappa\,D H(0,y,q)\) with \(\Omega((v,r),(y,q))=q\cdot v-r\cdot y\). The clock is adjoined with velocity one. Use \(\kappa=1\) for a log-scale generator. For the [background reference parameter](LatticeReduced.md) with \(ds/d\tau=-c/4\), choose \(\kappa=-4/c\), \(c\ne0\). Then `e.background_equations hc τ ht i b` gives the unscaled Hamilton equations for \(H\) along \(t=s+(-c/4)\tau\). This is a calibration on the homogeneous background.

## Conservation and uniqueness

The charge is the existing [ADM residual translation test](LatticeCharge.md). For wave vector \(k_i\), the infinitesimal translation in direction \(j\) acts on each pair as \(k_{ij}(-x_{i1},x_{i0})\), and likewise on \(p\). Write \(T_j d\) for the combined variation with zero clock component. `moment_hasDerivAt` first proves the identity

\[
 \frac{d}{dt}\sum_{i\in S}k_{ij}
   \big(x_{i0}p_{i1}-x_{i1}p_{i0}\big)
   =-\kappa\,D H_{\gamma(t)}(T_j\gamma(t)).
\]

Translation invariance makes the right hand side zero. `moment_conserved` applies on any connected open time domain. `e.conserved t ht` gives equality of the entire moment vector, even for charged data. Individual site contributions may change.

`exists_continuous_canonicalFlow` gives a jointly continuous family on an open set of initial data and times, with a uniform Lipschitz bound in initial data at equal elapsed log scale. Picard–Lindelöf supplies the family. Joint continuity lets us shrink the initial neighborhood and time interval together to retain \(P\), regularity and invariance. `e.smooth` proves smoothness in time. `e.germ_unique` compares solutions on an unspecified neighborhood of the initial time. `e.unique` gives equality on the entire stated interval for any competitor obeying the same ODE and initial value. `e.restart` gives equality on the full overlap after restarting from an intermediate datum.

This is classical finite-dimensional evolution. The smooth chart Hamiltonian, symmetry and reconstruction hypotheses are inputs. The conclusion concerns the constraints on each reconstructed slice. It supplies no perturbed lapse or shift evolution, spacetime Einstein solution, global continuation, continuum limit or quantization.
