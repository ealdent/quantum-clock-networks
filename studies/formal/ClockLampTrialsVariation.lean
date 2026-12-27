import Formal.ClockLampTrialsProtocol

/-!
The chance of each answer is Lipschitz in the two
probability curves, even when later queries are selected
adaptively. A strict majority excludes all other answers.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampTrials
open Readout Resonance Register Offset Apparatus Grouped

open LampReturn LampMirror
variable {a h ε : ℝ} {α β : ℂ} {Y Z : Type}
open LampDirection
variable {x y : Bool → ℝ → ℝ} {P : LampMirror.Task Y}

namespace Trial

theorem conflict (D : Trial Y) (g : Valid x) {r s : Y} (d : r ≠ s) :
    D.hit x r + D.hit x s ≤ 1 := by
  have l {p u v w z : ℝ} (h : p ∈ Set.Icc (0:ℝ) 1) (b : u+v ≤ 1) (c : w+z ≤ 1) :
      p*u + (1-p)*w + (p*v + (1-p)*z) ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left b h.1,
      mul_le_mul_of_nonneg_left c (sub_nonneg.mpr h.2)]
  induction D with
  | wait => simp [hit]
  | report y =>
    by_cases e : y = r
    · simp [hit,e,d]
    by_cases v : y = s <;> simp [hit,e,v,d.symm]
  | ask c s _ _ h k => exact l (g c s) h k
  | coin _ p _ _ h k => exact l p h k

theorem variation (D : Trial Y) (g : Valid x) (h : Valid y) (e : 0 ≤ ε)
    (d : ∀ j s, |y j s - x j s| ≤ ε) (r : Y) :
    |D.hit y r - D.hit x r| ≤ D.calls * ε := by
  induction D with
  | wait => simp [calls,hit]
  | report => simp [calls,hit]
  | ask c s u v f k =>
    rw [calls,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact LampReturn.Plan.branch (h c s) (u.bounds g r) (v.bounds g r) (d c s)
      (f.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left _ _) e))
      (k.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right _ _) e))
  | coin p l u v f k =>
    have w : |p-p| ≤ 0 := by simp
    rw [calls,← add_zero ((↑(max u.calls v.calls):ℝ)*ε)]
    exact LampReturn.Plan.branch l (u.bounds g r) (v.bounds g r) w
      (f.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left _ _) e))
      (k.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right _ _) e))

end Trial

end ClockNetwork.LampTrials
