import SliceAccuracyRoundRepair
import SliceAccuracyBase

/-! # Uniform repair on all Hilbert spaces, with an explicit error budget -/
noncomputable section
namespace ADM.Slice.Accuracy
open Pair Round
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1350000

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [Fintype ι] {P : ι → Op E} {δ ε : ℝ}

/-- Changing the enumeration simply relabels the answer. -/
theorem repair_relabel {κ : Type} [Fintype κ] (e : κ ≃ ι) (P : ι → Op E) (i : κ) :
    repair (P ∘ e) i = repair P (e i) := by
  have h : aggregate (P ∘ e) = aggregate P :=
    Equiv.sum_comp e (fun j => snap (P j))
  rw [repair,repair,h]
  rfl

/-- Sharp sectors are fixed by the construction. -/
theorem repair_exact (ha : ∀ i, IsSelfAdjoint (P i)) (ht : ∑ i, P i = 1)
    (hx : ∀ i j, i ≠ j → P i * P j = 0) : repair P = P := by
  classical
  have hz (i j : ι) (he : i ≠ j) : ‖P i * P j‖ ≤ 0 := by rw [hx i j he,norm_zero]
  funext i
  have h := (repair_spec ha ht le_rfl hz (by simp)).2.2.2 i
  rwa [mul_zero,norm_le_zero_iff,sub_eq_zero] at h

/-- A single pairwise tolerance for a prescribed target operator-norm error. -/
def roundingRadius (ι : Type) [Fintype ι] (ε : ℝ) : ℝ :=
  min (1 / (4 * (Fintype.card ι : ℝ)^2 + 1))
    (ε / (14 * (Fintype.card ι : ℝ) + 1))

theorem roundingRadius_pos (ι : Type) [Fintype ι] (he : 0 < ε) :
    0 < roundingRadius ι ε := by
  unfold roundingRadius
  positivity

theorem repair_within [DecidableEq ι] (he : 0 < ε)
    (ha : ∀ i, IsSelfAdjoint (P i)) (ht : ∑ i, P i = 1)
    (hx : ∀ i j, i ≠ j → ‖P i * P j‖ ≤ roundingRadius ι ε) :
    (∀ i, IsSelfAdjoint (repair P i)) ∧ (∑ i, repair P i = 1) ∧
    (∀ i j, repair P i * repair P j = if i = j then repair P i else 0) ∧
    ∀ i, ‖repair P i - P i‖ ≤ ε := by
  have hd := roundingRadius_pos ι he
  have h₁ : roundingRadius ι ε * (4 * (Fintype.card ι : ℝ)^2 + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have h₂ : roundingRadius ι ε * (14 * (Fintype.card ι : ℝ) + 1) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨hs,hSum,hm,hb⟩ := repair_spec ha ht hd.le hx (by linarith only [hd,h₁])
  exact ⟨hs,hSum,hm,fun i => (hb i).trans (by linarith only [hd,h₂])⟩

theorem rounding (ι : Type) [Fintype ι] [DecidableEq ι] {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [CompleteSpace E] (P : ι → Op E), (∀ i, IsSelfAdjoint (P i)) →
      (∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re) → (∑ i, P i = 1) →
      (∀ i j, i ≠ j → ‖P i * P j‖ ≤ δ) →
      ∃ Q : ι → Op E, (∀ i, IsSelfAdjoint (Q i)) ∧ (∑ i, Q i = 1) ∧
        (∀ i j, Q i * Q j = if i = j then Q i else 0) ∧ ∀ i, ‖Q i - P i‖ ≤ ε := by
  refine ⟨roundingRadius ι ε,roundingRadius_pos ι he,?_⟩
  intro E _ _ _ P ha _ ht hx
  exact ⟨repair P,repair_within he ha ht hx⟩

theorem Device.rounding [DecidableEq ι] (D : Device ι) (he : 0 < ε)
    (hx : ∀ i j, i ≠ j → ‖D.effect i * D.effect j‖ ≤ roundingRadius ι ε) :
    ∃ Q : ι → Op D.H, (∀ i, IsSelfAdjoint (Q i)) ∧ (∑ i, Q i = 1) ∧
      (∀ i j, Q i * Q j = if i = j then Q i else 0) ∧
      ∀ i, ‖Q i - D.effect i‖ ≤ ε :=
  ⟨repair D.effect,repair_within he D.self D.total hx⟩

#print axioms repair_relabel
#print axioms repair_exact
#print axioms repair_within
#print axioms rounding
#print axioms Device.rounding
end ADM.Slice.Accuracy
