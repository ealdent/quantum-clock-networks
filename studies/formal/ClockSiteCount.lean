import Formal.ClockSiteMarginal

/-!
Count roots and contacts for a fixed site over every possible
origin. The all-vacant row still counts in the denominator.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EdgeBell
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

theorem number : picturesSum (n:=n) (fun _ => 1) = volume n := by
  simp only [picturesSum,sum_const,card_univ,Fintype.card_option,gap_count,ZMod.card,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one,volume,Circle.multiplicity]

variable (i : ZMod n)
theorem roots : picturesSum (fun x => bit (root x i)) = Circle.multiplicity n - 1 := by
  have a (t : ZMod n) (g : Gap n) :
      root (word t g) i ↔ i = t := by
    rw [OrderBell.single (word_valid t g),and_iff_left]
    exact (word_active ..).mpr (Or.inl (by rw [here]; exact Nat.zero_le _))
  have h (t : ZMod n) : ¬ root (Circle.choose t none).val.2 i := fun k => k.1 rfl
  have f (t : ZMod n) (g : Gap n) :
      root (Circle.choose t (some g)).val.2 i ↔ i = t := a t g
  simp only [picturesSum,Fintype.sum_option,bit,if_neg (h _),zero_add,f,sum_const,card_univ,
    gap_count,nsmul_eq_mul]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp only [if_true,mul_one,Circle.multiplicity,add_sub_cancel_right]
  intro t _ e; rw [if_neg e.symm,mul_zero]

theorem contacts (r : Bool) :
    picturesSum (fun x => bit (contactAt r i x)) = Circle.multiplicity n - n := by
  have k (t : ZMod n) : ¬ contactAt r i (Circle.choose t none).val.2 := fun a => a.1.1 rfl
  have h (t : ZMod n) (g : Gap n) :
      bit (contactAt r i (Circle.choose t (some g)).val.2) =
      if i = t then (if word t g (go r t) ≠ none then (1:ℝ) else 0) else 0 := by
    change bit (contactAt r i (word t g)) = _
    by_cases p : i = t
    · subst t
      have f : root (word i g) i :=
        (OrderBell.single (word_valid i g) _).mpr ⟨rfl,(word_active ..).mpr
          (Or.inl (by rw [here]; exact Nat.zero_le _))⟩
      simp [bit,contactAt,f]
    simp [bit,contactAt,OrderBell.single (word_valid t g),p]
  have d (t : ZMod n) : bit (contactAt r i (Circle.choose t none).val.2) = 0 := if_neg (k t)
  simp only [picturesSum,Fintype.sum_option,d,zero_add,h]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp only [if_true,good_count]
  intro t _ e; simp only [if_neg e.symm,sum_const_zero]

end ClockNetwork.EdgeBell
