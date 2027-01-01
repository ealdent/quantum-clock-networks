import TorusQuadraticAdapt

/-! # Passive detection of arbitrary bounded operations without probing the other modes. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (AllMode neutral End Space)
open TorusUnitary (Path)
variable {a s c : ℝ} {u : Atlas s c}
  (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (A : Finset Site)

theorem pull_dist (U : ℝ → ↥neutral ≃ₗᵢ[ℂ] ↥neutral)
    (P : End) (t : ℝ) (x y : ↥neutral) :
    ‖pull U P t t x - y‖ = dist (P (U t x)) (U t y) := by
  rw [← dist_eq_norm,← (U t).isometry.dist_eq,pull,LinearIsometryEquiv.apply_symm_apply]

/-- On a prescribed input and output the error only sees the nonlinear
comparison on these two vectors. -/
theorem transfer_finite {P : End} (hp : Supported A P) (hb : ‖P‖ ≤ 1)
    (x y : ↥neutral) (t : ℝ) :
    ‖pull (clockU β ρ w) P t t x - y‖ ≤
      ‖pull (localU β ρ w A) P t t x - y‖ +
      ‖clockU β ρ w t x - evolution β ρ w t x‖ +
      ‖clockU β ρ w t y - evolution β ρ w t y‖ := by
  rw [← forget β ρ w A hp,pull_dist,pull_dist,← dist_eq_norm,← dist_eq_norm]
  let U := clockU β ρ w t
  let V := evolution β ρ w t
  have h := (dist_triangle (P (U x)) (P (V x)) (U y)).trans
    (add_le_add le_rfl (dist_triangle (P (V x)) (V y) (U y)))
  have h' : dist (P (U x)) (P (V x)) ≤ dist (U x) (V x) := by
    rw [dist_eq_norm,← map_sub,dist_eq_norm]
    exact (P.le_of_opNorm_le hb _).trans_eq (one_mul _)
  rw [dist_comm (V y) (U y)] at h
  exact h.trans ((add_le_add h' le_rfl).trans_eq (by dsimp [U,V]; ac_rfl))

theorem pull_inner (U : ℝ → ↥neutral ≃ₗᵢ[ℂ] ↥neutral)
    (P : End) (t : ℝ) (x y : ↥neutral) :
    ⟪x,pull U P t t y⟫_ℂ = ⟪U t x,P (U t y)⟫_ℂ := by
  rw [← (U t).inner_map_map x,pull,LinearIsometryEquiv.apply_symm_apply]

theorem passive_error {P : End} (hp : Supported A P) (hb : ‖P‖ ≤ 1)
    {x y : ↥neutral} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (t : ℝ) :
    ‖⟪clockU β ρ w t x,P (clockU β ρ w t y)⟫_ℂ -
      ⟪localU β ρ w A t x,P (localU β ρ w A t y)⟫_ℂ‖ ≤
      ‖clockU β ρ w t x - evolution β ρ w t x‖ +
      ‖clockU β ρ w t y - evolution β ρ w t y‖ := by
  rw [← pull_inner (localU β ρ w A),← forget β ρ w A hp,pull_inner]
  let U := clockU β ρ w t
  let V := evolution β ρ w t
  have h1 := norm_inner_le_norm (𝕜:=ℂ) (U x - V x) (P (U y))
  have h2 := norm_inner_le_norm (𝕜:=ℂ) (V x) (P (U y) - P (V y))
  have hc : ∀ z, ‖P z‖ ≤ ‖z‖ := fun z => (P.le_of_opNorm_le hb z).trans_eq (one_mul _)
  rw [inner_sub_left] at h1
  rw [inner_sub_right,←map_sub] at h2
  apply (norm_sub_le_norm_sub_add_norm_sub _ ⟪V x, P (U y)⟫_ℂ _).trans
  refine add_le_add (h1.trans ?_) (h2.trans ?_)
  · exact mul_le_of_le_one_right (norm_nonneg _) ((hc _).trans (by rwa [U.norm_map]))
  · exact (mul_le_of_le_one_left (norm_nonneg _) (by rwa [V.norm_map])).trans (hc _)
#print axioms pull_dist
#print axioms transfer_finite
#print axioms pull_inner
#print axioms passive_error

end ADM.Quantum.Osgood.Quadratic
