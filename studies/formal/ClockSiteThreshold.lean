import Formal.ClockSiteBound

/-!
A constructive iff for exceeding 2 in the two-angle family.
No small-angle approximation and no optimizing oracle are needed.
Zero discriminant gives no strict advantage.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EdgeBell
open Token Circle OrderBell

variable {q : ℕ}

open scoped Real
def fromSine (s : ℝ) (a : s^2 ≤ 1) : Fresh.Axes :=
  ⟨√(1-s^2),s,by rw [Real.sq_sqrt (sub_nonneg.mpr a)]; ring⟩

variable {n : ℕ} {b : ℝ}
variable (a : 2 < n) (h : 0 ≤ b) (l : b ≤ 1) (p : 0 < discriminant n b)
include a h l p

theorem trial_angles :
    ∃ v : Directions, (v true).s^2 = trial n b ∧
      (v false).s = -slope n b * (v true).s ∧ 0 ≤ 1-(v false).c ∧
      1-(v false).c ≤ 1-(v true).c ∧ 1-(v true).c ≤ trial n b ∧
      R n*(1-(v false).c) ≤ trial n b := by
  obtain ⟨j,k⟩ := trial_range a h l p
  obtain ⟨r,u⟩ := slope_bounds a h
  let s := √(trial n b)
  let d := -slope n b * s
  have f : s^2 = trial n b := Real.sq_sqrt j.le
  have w : d^2 = slope n b ^ 2 * trial n b := by unfold d; rw [mul_pow,neg_sq,f]
  have t : d^2 ≤ trial n b := by
    rw [w]; exact mul_le_of_le_one_left j.le (pow_le_one₀ r u)
  let v : Directions := fun i => if i then fromSine s (f.le.trans k) else fromSine d (t.trans k)
  refine ⟨v,f,rfl,(deficit t k).1,?_,(deficit f.le k).2.trans f.le,?_⟩
  · exact sub_le_sub_left (Real.sqrt_le_sqrt (sub_le_sub_left (t.trans f.ge) 1)) 1
  have m : 0 ≤ R n := by unfold R; linarith [span a]
  refine (mul_le_mul_of_nonneg_left (deficit t k).2 m).trans ?_
  rw [w,← mul_assoc]
  exact mul_le_of_le_one_left j.le (slope_control a h l)

theorem sufficient : ∃ v, 2 < predicted n v b := by
  obtain ⟨v,f,w,t,d,r,s⟩ := trial_angles a h l p
  refine ⟨v,(above a v b).mpr ?_⟩
  have k := span a
  have u := divisor a h
  have j := (trial_range a h l p).1
  have y : (b+R n)*(v false).s+b*(v true).s = 0 := by
    rw [w,slope]; field_simp; ring
  have m : (K n+5)*trial n b^2 < strength n b*trial n b := by
    rw [sq,← mul_assoc]
    apply mul_lt_mul_of_pos_right _ j
    have g : 0 < strength n b := div_pos p u
    have z : 0 < K n+5 := by linarith
    unfold trial
    field_simp
    linarith
  have l' := mul_lt_mul_of_pos_left ((loss a t d r s).trans_lt m) u
  rw [← mul_assoc _ (strength ..),strength,mul_div_cancel₀ _ u.ne'] at l'
  apply pos_of_mul_pos_right _ u.le
  rw [decomposition,square,y,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,f]
  exact sub_pos.mpr l'

omit p in
theorem cutoff : (∃ v, 2 < predicted n v b) ↔ 0 < discriminant n b :=
  ⟨fun ⟨v,k⟩ => necessary a h v k,sufficient a h l⟩

omit p in
theorem physical_cutoff [NeZero n] [Fact (2 < n)] [NeZero q] (i : ZMod n) (u : Wave n q)
    (e : (n:ZMod q) ≠ 0) (g : Wall.energy (fixed (graph n)) u = 0) (s : weight u = 1) :
    (∃ v, 2 < noisy i v u b) ↔ 0 < discriminant n b := by
  simp only [exact_noise _ _ i u e g s]
  exact cutoff a h l

end ClockNetwork.EdgeBell
