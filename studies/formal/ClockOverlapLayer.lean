import Formal.ClockOverlapPointer

/-! The pointer layer has no prescribed value. Unequal neighbours
cost one, as does disagreement with the local projection at a defect.
All statements concern one joint state on the enlarged space. -/
noncomputable section
namespace ClockNetwork.Overlap.Book
open Finset Resident
open Resident.Ring (Mask ahead)
variable {n : ℕ} [NeZero n]

def strain (z : Mask n) := (univ.filter fun i => z i ≠ z (ahead i)).card

theorem same (z : Mask n) (a : strain z = 0) (i j : Fin n) : z i = z j := by
  have t : ∀ i, z i = z (ahead i) := by simpa [strain,card_eq_zero,filter_eq_empty_iff] using a
  have k (r : ℕ) (l : r < n) : z ⟨r,l⟩ = z 0 := by
    induction r with
    | zero => rfl
    | succ r ih =>
      have d : ahead (⟨r,by omega⟩ : Fin n) = ⟨r+1,l⟩ := by
        ext
        simp [ahead,show r+1 ≠ n by omega]
      rw [← d,← t]
      exact ih _
  exact (k _ i.isLt).trans (k _ j.isLt).symm

omit [NeZero n] in
@[simp] theorem no_strain (b : Bool) : strain (blank b : Mask n) = 0 := by
  simp [strain,blank]

def surcharge (z : Mask n) (f : State n) := strain z * Law.mass f + probe z f

omit [NeZero n] in
theorem surcharge_nn (z : Mask n) (f : State n) : 0 ≤ surcharge z f :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Law.positive_mass _)) (probe_nn _ _)

abbrev Joint (n : ℕ) := Mask n → State n
def weight (F : Joint n) := ∑ z, Law.mass (F z)
def wrong_at (q : Mask n) (F : Joint n) (i : Fin n) :=
  ∑ z, if z i = obstructed (test q) then 0 else Law.mass (F z)

variable {q : Mask n} {μ κ : ℝ} (h : 2 ≤ n)
def total (q : Mask n) (μ : ℝ) (F : Joint n) :=
  ∑ z, (level h q μ (F z) + surcharge z (F z))

theorem at_most (k : Setting q μ κ) : margin μ κ ≤ 1 := by
  have a : margin μ κ ≤ μ := min_le_left _ _
  have b : margin μ κ ≤ κ-μ := min_le_right _ _
  linarith [k.low]

theorem miss (q : Mask n) (z : Mask n) (f : State n) (i : Fin n)
    (t : z i ≠ obstructed (test q)) : Law.mass f ≤ loss q f + surcharge z f := by
  by_cases u : strain z = 0
  · have eq : z = blank (z i) := funext (fun j => same z u j i)
    have d := detects q (z i) t f
    rw [← eq] at d
    simpa [surcharge,u] using d
  · have b := le_mul_of_one_le_left (Law.positive_mass f)
      (show (1:ℝ) ≤ strain z by exact_mod_cast Nat.one_le_iff_ne_zero.mpr u)
    exact b.trans ((le_add_of_nonneg_right (probe_nn z f)).trans
      (le_add_of_nonneg_left (loss_nn q f)))

theorem pointwise (k : Setting q μ κ) (z : Mask n) (f : State n) (i : Fin n) :
    baseCost q μ * Law.mass f +
      margin μ κ * (if z i = obstructed (test q) then 0 else Law.mass f) ≤
      level h q μ f + surcharge z f := by
  split
  · rw [mul_zero,add_zero]
    exact (least h k f).trans (le_add_of_nonneg_right (surcharge_nn _ _))
  · next t =>
    have a := mul_le_mul_of_nonneg_left (miss q z f i t) (positive_margin k).le
    have b := mul_le_of_le_one_left (surcharge_nn z f) (at_most k)
    rw [mul_add] at a
    linarith only [a,b,excess h k f]

theorem local_bound (k : Setting q μ κ) (F : Joint n) (i : Fin n) :
    baseCost q μ * weight F + margin μ κ * wrong_at q F i ≤ total h q μ F := by
  rw [total,weight,wrong_at,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun z _ => pointwise h k z (F z) i

end ClockNetwork.Overlap.Book
