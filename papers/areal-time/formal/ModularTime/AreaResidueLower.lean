import ModularTime.AreaResidueMean

/-! Two-term lower bound and the entire large-spacing plateau in the
residue variable. No choice of the finite cutoff affects the result. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.PhaseLattice
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Finset
variable {s r d : ℝ} {n m : ℕ}

theorem Ready.more (h : Ready s r d n) (hm : n ≤ m) : Ready s r d m := by
  refine ⟨h.pos,h.cap,h.step,h.residue,h.cut.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) h.step.le)) h.pos.le

theorem same_price (h : Ready s r d n) (hm : Ready s r d m) :
    price s r d n = price s r d m := by
  rw [price_eq,price_eq]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro u hu
  rw [lattice_count h hu,lattice_count hm hu]

theorem first_two (h : Ready s r d n) :
    s+r+d*max (1-√(s*r)) 0+d*max (1-√(s*(r+d))) 0 ≤ price s r d n := by
  have he : price s r d 2 ≤ price s r d (n+2) := by
    unfold price
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ h.step.le
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun _ _ _ => le_max_right _ _)
  rw [← same_price h (h.more (Nat.le_add_right n 2))] at he
  simpa only [price,sum_range_succ,range_zero,sum_empty,zero_add,
    Nat.cast_zero,zero_mul,mul_zero,add_zero,Nat.cast_one,one_mul,mul_add,add_assoc] using he

theorem exact_one (s r d : ℝ) : price s r d 1 = s+r+d*max (1-√(s*r)) 0 := by
  simp [price]

theorem plateau (h : Ready s r d n) (hd : 2 ≤ d) :
    2+(√s-√r)^2 ≤ price s r d n := by
  have ht := h.residue.1
  have hi := h.pos
  have h₁ := mul_le_mul_of_nonneg_right hd (le_max_right (1-√(s*r)) 0)
  have h₂ := mul_nonneg h.step.le (le_max_right (1-√(s*(r+d))) 0)
  have h₃ := first_two h
  apply le_trans _ h₃
  rw [sub_sq]
  rw [sqrt_mul hi.le] at h₁
  have h₄ := le_max_left (1-√s*√r) 0
  rw [sqrt_mul hi.le]
  linarith only [sq_sqrt hi.le,sq_sqrt ht,h₁,h₂,h₄]

end ModularTime.Gowdy.HistoryReader.PhaseLattice
