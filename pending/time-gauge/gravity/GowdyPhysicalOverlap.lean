import GowdyDetector
import GowdyPhysical
import GowdyFockOverlap
import QuantumOptimal

/-! # The physical states distinguish every area, with nonzero optimal risk -/
noncomputable section
namespace ADM.Gowdy.Physical
open Product Weyl Binary
open scoped InnerProductSpace
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000

theorem transport_overlap (s t u : Time) :
    ‖⟪transport s t vacuumKet,transport s u vacuumKet⟫_ℂ‖ =
      Real.exp (-2 * Fock.distanceExponent s t u) := by
  have he (i : ℕ) :
      ‖⟪two s t i Position₂.h.val,two s u i Position₂.h.val⟫_ℂ‖ =
        Real.exp (-2 * Fock.loss (Fock.comparisonStep s t u i)) := by
    have hh : ‖⟪Fock.one s t i Weyl.vacuum,Fock.one s u i Weyl.vacuum⟫_ℂ‖ =
        Real.exp (-Fock.loss (Fock.comparisonStep s t u i)) :=
      (Fock.relative_overlap _ _ (Fock.determinant s t i) (Fock.determinant s u i)).trans
        (Fock.log_weight _ (Fock.comparison_det s t u i))
    change ‖⟪two s t i vacuum₂,two s u i vacuum₂⟫_ℂ‖ = _
    rw [two,two,vacuum₂,pair_ket₂,pair_ket₂,inner_ket₂,norm_mul,hh,← Real.exp_add]
    congr 1
    ring
  have hi := overlap_exp (two_allowed s t) (two_allowed s u) _
    ((Fock.finite_loss s t u).mul_left (-2)) he
  rw [tsum_mul_left] at hi
  exact hi

theorem state_overlap (s t u : Time) :
    ‖⟪state s t,state s u⟫_ℂ‖ = Real.exp (-2 * Fock.distanceExponent s t u) := by
  obtain ⟨a,ha,h₁⟩ := state_phase s t
  obtain ⟨b,hb,h₂⟩ := state_phase s u
  change ‖⟪(state s t).val,(state s u).val⟫_ℂ‖ = _
  rw [h₁,h₂,Fock.inner_phase _ _ ha hb,transport_overlap]

theorem nonorthogonal (s t u : Time) : 0 < ‖⟪state s t,state s u⟫_ℂ‖ :=
  (Real.exp_pos _).trans_eq (state_overlap s t u).symm

theorem distinct (s t u : Time) (h : t ≠ u) : ‖⟪state s t,state s u⟫_ℂ‖ < 1 := by
  by_contra! he
  apply h
  apply Endpoints.passive s t u
  intro i
  have hw := bias_sq (Endpoints.look_effect i) (state_unit s t) (state_unit s u)
  nlinarith [sq_nonneg (prob (Endpoints.look i) (state s t) - prob (Endpoints.look i) (state s u))]

theorem strict_loss (s t u : Time) (h : t ≠ u) : 0 < Fock.distanceExponent s t u := by
  have hl := distinct s t u h
  rw [state_overlap,Real.exp_lt_one_iff] at hl
  linarith

def optimum (s t u : Time) :=
  (1-Real.sqrt (1-Real.exp (-4 * Fock.distanceExponent s t u)))/2

theorem optimum_eq (s t u : Time) :
    optimum s t u = (1-Real.sqrt (1-‖⟪state s t,state s u⟫_ℂ‖^2))/2 := by
  rw [optimum,state_overlap,pow_two,← Real.exp_add]
  ring_nf

theorem attainable (s t u : Time) :
    ∃ A : fixed →ₗ[ℂ] fixed, Effect A ∧ Preserves (state s t) (state s u) A ∧
      (∀ v, A (A v) = A v) ∧ risk A (state s t) (state s u) = optimum s t u := by
  rw [optimum_eq]
  exact optimal (state_unit s t) (state_unit s u)

theorem minimum (s t u : Time) {A : fixed →ₗ[ℂ] fixed} (ha : Effect A) :
    optimum s t u ≤ risk A (state s t) (state s u) := by
  rw [optimum_eq]
  exact lower ha (state_unit s t) (state_unit s u)

theorem positive_optimum (s t u : Time) : 0 < optimum s t u := by
  obtain ⟨A,ha,_,_,he⟩ := attainable s t u
  exact (positive_risk ha (state_unit s t) (state_unit s u) (nonorthogonal s t u)).trans_eq he

theorem better_than_guessing (s t u : Time) (h : t ≠ u) : optimum s t u < 1/2 := by
  have he := distinct s t u h
  have hp : 0 < 1-‖⟪state s t,state s u⟫_ℂ‖^2 := by
    nlinarith [nonorthogonal s t u]
  rw [optimum_eq]
  linarith [Real.sqrt_pos.mpr hp]

#print axioms transport_overlap
#print axioms state_overlap
#print axioms nonorthogonal
#print axioms distinct
#print axioms strict_loss
#print axioms attainable
#print axioms minimum
#print axioms positive_optimum
#print axioms better_than_guessing
end ADM.Gowdy.Physical
