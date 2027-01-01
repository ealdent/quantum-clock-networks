import GowdyArealMixPath
import GowdyArealMixBack

/-! # Mixed Hamiltonian variables in the physical canonical flow

A realized chart determines the corrected log-scale momentum, the
unscaled mean position, its integrated momentum and the centered
normalized oscillators. Both scalar rates are Hamiltonian derivatives.
-/
noncomputable section
namespace ADM.Gowdy.ArealMix
open Filter MeasureTheory Real Cauchy ArealMean ArealMass ArealReduction
open OrbitFourier (mean)
open ArealCanonical (Q P)
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

variable {ε L R s c : ℝ} {d : Data} {φ γ : Field}

variable {x y : ArealReduction.Chart} {S : ℝ}

theorem centered_shell (hx : Shell x) :
    (center x.data).Circle ∧ (center x.data).momentum = 0 :=
  ⟨center_circle hx.1, (momentum_split hx.1).symm.trans hx.2⟩

theorem realized_scale (h : Realizes ε L R x φ γ) :
    piMixed ε L φ γ R =
      shifted ε L (mean (original ε L R x.data).g) x.piL := by
  rw [piMixed, position_trace h.dev.trace, piAt_eq h.dev.trace, h.pi]

theorem realized_scale_rate (h : Realizes ε L R x φ γ)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) :
    HasDerivAt (piMixed ε L φ γ)
      (-deriv (hamiltonian ε R (center x.data) (p₀ ε L (original ε L R x.data))) x.ell) R := by
  have he := backreaction h.dev hε hL hR
  rw [(invert hε hL hR _).2, ← h.ell] at he
  exact he

theorem momentum_partial (ε : ℝ) (hL : 0 < L) (hR : 0 < R) (z : Data) (p : ℝ) :
    HasDerivAt (fun q => hamiltonian ε R z q (log L)) (ε*p / (M L * R)) p := by
  simp_rw [hamiltonian_log _ _ hL]
  refine ((((hasDerivAt_id' p).pow 2).const_mul ε).div_const
    (2 * M L * R) |>.const_add _).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, M]
  field_simp

theorem realized_position_rate (h : Realizes ε L R x φ γ)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) :
    HasDerivAt (positionAt L φ)
      (deriv (fun p => hamiltonian ε R (center x.data) p x.ell)
        (p₀ ε L (original ε L R x.data))) R := by
  rw [h.ell, (momentum_partial _ hL hR _ _).deriv, p₀_eq]
  refine (position_rate h.dev hL hR).congr_deriv ?_
  have hm := M_pos hL
  field_simp
  rw [hε, mul_one]

/-- Free motion of the original mean and the unchanged transfer of every
centered oscillator between two slices of the same development. -/
theorem evolution (h : Realizes ε L R x φ γ) (k : Realizes ε L S y φ γ)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (hS : 0 < S) :
    mean (original ε L S y.data).g = mean (original ε L R x.data).g +
      p₀ ε L (original ε L R x.data) * elapsed ε L R S ∧
    p₀ ε L (original ε L S y.data) = p₀ ε L (original ε L R x.data) ∧
    ∀ i, oscillators (center y.data) i =
      Weyl.Label.transfer (step ε hL hR hS i) (oscillators (center x.data) i) := by
  have hi := ArealMass.flow hε hL (h.dev.necessary (div_pos hR hL)).1
    (div_pos hR hL) (div_pos hS hL)
  rw [← same_wave h k hL hR hS, elapsed_area ε hL] at hi
  refine ⟨hi.1, hi.2, fun i => ?_⟩
  rw [oscillators_center, oscillators_center]
  exact ArealReduction.evolution h k hε hL hR hS i

#print axioms centered_shell
#print axioms realized_scale
#print axioms realized_scale_rate
#print axioms momentum_partial
#print axioms realized_position_rate
#print axioms evolution

end ADM.Gowdy.ArealMix
