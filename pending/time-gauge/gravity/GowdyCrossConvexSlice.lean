import GowdyCrossConvexBound

/-! # Equality cases on a single slice -/
noncomputable section
namespace ADM.Gowdy.Cross.Convex
open Real Canonical
set_option maxHeartbeats 850000

variable {φ ψ F : Field} {p : ℝ × ℝ} {t : ℝ}

private theorem total_shift (hF : Smooth1 F) (hf : Periodic F) (ht : 0 < t) (a : ℝ) :
    total F t a = ∫ x in 0..2*π, F (t,x) := by
  have hc := space_cont hF.cont ht
  have h := intervalIntegral.integral_comp_add_right (fun x => F (t,x)) (a := 0) (b := a) (2*π)
  simp only [hf t ht,zero_add] at h
  unfold total
  apply add_left_cancel (a := ∫ x in 0..a, F (t,x))
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a (a+2*π)),
    add_comm (∫ x in 0..a, F (t,x)) (∫ x in 0..2*π, F (t,x)),h]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (2*π)) (hc.intervalIntegrable (2*π) (a+2*π))).symm

theorem slice_zero (hF : Smooth1 F) (hf : Periodic F) (ht : 0 < t)
    (hn : ∀ x, 0 ≤ F (t,x)) :
    t * (∫ x in 0..2*π, F (t,x)) = 0 ↔ ∀ x, F (t,x) = 0 := by
  constructor
  · intro hz x
    refine vanishing_density hF ht hn x ?_
    rw [total_shift hF hf ht x]
    exact ((mul_eq_zero.mp hz).resolve_left ht.ne').le
  · intro hz
    simp only [hz,intervalIntegral.integral_zero,mul_zero]

private theorem weighted_zero {w a b : ℝ} (hw : 0 < w) :
    a^2 + w * b^2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h₁ : a^2 = 0 := le_antisymm
      (by linarith [mul_nonneg hw.le (sq_nonneg b)]) (sq_nonneg _)
    have h₂ := (mul_eq_zero.mp (by simpa only [h₁,zero_add] using h : w * b^2 = 0)).resolve_left hw.ne'
    exact ⟨sq_eq_zero_iff.mp h₁,sq_eq_zero_iff.mp h₂⟩
  · rintro ⟨rfl,rfl⟩
    ring

theorem production_zero_iff (φ ψ : Field) (hp : 0 < p.1) :
    production φ ψ p = 0 ↔ dx φ p = 0 ∧ dt ψ p = 0 :=
  weighted_zero (weight_pos φ hp)

theorem remainder_zero_iff (φ ψ : Field) (hp : 0 < p.1) :
    remainder φ ψ p = 0 ↔ dt φ p = 0 ∧ dx ψ p = 0 :=
  weighted_zero (weight_pos φ hp)

theorem density_zero_iff (φ ψ : Field) (hp : 0 < p.1) :
    density φ ψ p = 0 ↔ dt φ p = 0 ∧ dx φ p = 0 ∧ dt ψ p = 0 ∧ dx ψ p = 0 := by
  rw [density_split,mul_eq_zero,or_iff_right (half_pos hp).ne',
    add_eq_zero_iff_of_nonneg (production_nonneg φ ψ hp) (remainder_nonneg φ ψ hp),
    production_zero_iff φ ψ hp,remainder_zero_iff φ ψ hp]
  tauto

theorem growth_zero_iff (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hf : Periodic φ) (hh : Periodic ψ) (ht : 0 < t) :
    growth φ ψ t = 0 ↔ ∀ x, dx φ (t,x) = 0 ∧ dt ψ (t,x) = 0 := by
  have hp : Periodic (production φ ψ) := by
    intro u hu x
    simp only [production,weight,hf u hu x,hf.space hφ.regular u hu x,hh.time u hu x]
  rw [growth,slice_zero (production_smooth hφ hψ) hp ht
    (fun x => production_nonneg φ ψ (p := (t,x)) ht)]
  exact forall_congr' fun x => production_zero_iff φ ψ (p := (t,x)) ht

theorem E_zero_iff (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hf : Periodic φ) (hh : Periodic ψ) (ht : 0 < t) :
    E φ ψ t = 0 ↔ ∀ x,
      dt φ (t,x) = 0 ∧ dx φ (t,x) = 0 ∧ dt ψ (t,x) = 0 ∧ dx ψ (t,x) = 0 := by
  rw [E,slice_zero (density_smooth hφ hψ) (density_periodic hφ.regular hψ.regular hf hh) ht
    (fun x => density_nonneg φ ψ (p := (t,x)) ht)]
  exact forall_congr' fun x => density_zero_iff φ ψ (p := (t,x)) ht

#print axioms slice_zero
#print axioms production_zero_iff
#print axioms remainder_zero_iff
#print axioms density_zero_iff
#print axioms growth_zero_iff
#print axioms E_zero_iff
end ADM.Gowdy.Cross.Convex
