import Formal.ClockOffsetCompression

/-!
The pin at one source is a single term acting only on
the private source and its own flag. It checks the selected
ray on every branch in which that source is ready.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (i : Bool) (M : Operator (ZMod d)) (u : Space d X → ℂ)

def pin (φ : Source d) : Operator (ZMod d) := 1 - Selection.outer φ

theorem pin_kernel (φ v : Source d) (h : weight φ = 1) :
    pin φ v = 0 ↔ ∃ c : ℂ, v = c • φ := by
  rw [pin,LinearMap.sub_apply,Module.End.one_apply,Selection.outer_apply,sub_eq_zero]
  constructor
  · exact fun p => ⟨_,p⟩
  rintro ⟨c,rfl⟩
  rw [Selection.dot_scale_r,dot_self,h,Complex.ofReal_one,mul_one]

def localCost := ∑ l, if ready i l then ∑ y, ∑ k, weight (M (port u i l y k)) else 0

theorem local_nonneg : 0 ≤ localCost i M u := by
  refine sum_nonneg fun l _ => ?_
  split
  · exact sum_nonneg fun y _ => sum_nonneg fun _ _ => weight_nn _
  exact le_rfl

theorem local_zero :
    localCost i M u = 0 ↔ ∀ l, ready i l → ∀ y k, M (port u i l y k) = 0 := by
  have k (l : Flags) (y : ZMod d) : 0 ≤ ∑ z, weight (M (port u i l y z)) :=
    sum_nonneg fun _ _ => weight_nn _
  have t (l : Flags) :
      0 ≤ if ready i l then ∑ y, ∑ z, weight (M (port u i l y z)) else 0 := by
    split
    · exact sum_nonneg fun y _ => k l y
    exact le_rfl
  rw [localCost,sum_eq_zero_iff_of_nonneg (fun l _ => t l)]
  simp only [mem_univ,forall_true_left]
  refine forall_congr' fun l => ?_
  by_cases h : ready i l
  · rw [if_pos h,sum_eq_zero_iff_of_nonneg (fun y _ => k l y)]
    simp [h,sum_eq_zero_iff_of_nonneg (fun _ _ => weight_nn _),Selection.weight_zero]
  simp [h]

end ClockNetwork.Offset
