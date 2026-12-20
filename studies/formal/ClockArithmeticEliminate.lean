import Formal.ClockArithmeticSchedule

/-!
A rational remainder is allowed. When each block sums to zero,
all six coefficient blocks and the remainder must vanish.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic

variable {S : Type} [CommRing S]
theorem zero_blend {n : ℕ} (x : Fin n → S) : blend x 0 = 0 := by simp [blend]

variable [IsDomain S] [CharZero S]
theorem eliminate (p7 : Frobenius S 7) (p11 : Frobenius S 11) (p19 : Frobenius S 19)
    (b0 : Family S 0 3) (b1 : Family S 1 3) (b2 : Family S 2 5)
    (b3 : Family S 3 5) (b4 : Family S 4 4) (b5 : Family S 5 3)
    (c0 : Fin 3 → ℤ) (c1 : Fin 3 → ℤ) (c2 : Fin 5 → ℤ)
    (c3 : Fin 5 → ℤ) (c4 : Fin 4 → ℤ) (c5 : Fin 3 → ℤ)
    (z0 : ∑ j, c0 j = 0) (z1 : ∑ j, c1 j = 0) (z2 : ∑ j, c2 j = 0)
    (z3 : ∑ j, c3 j = 0) (z4 : ∑ j, c4 j = 0) (z5 : ∑ j, c5 j = 0)
    (q : ℤ) (e : blend b0.y c0 + blend b3.y c3 + blend b5.y c5 +
      blend b1.y c1 + blend b2.y c2 + blend b4.y c4 + (q:S) = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 ∧ q = 0 := by
  have a0 : c0 = 0 := by
    apply funext
    apply test0.isolate p7 b0 c0 z0
    intro σ g
    have h := congrArg σ e
    simp only [map_add,map_intCast,map_zero,
      g.blends b3 (by decide) c3,
      g.blends b5 (by decide) c5,
      g.blends b1 (by decide) c1,
      g.blends b2 (by decide) c2,
      g.blends b4 (by decide) c4] at h
    linear_combination h - e
  rw [a0,zero_blend,zero_add] at e
  have a3 : c3 = 0 := by
    apply funext
    apply test3.isolate p11 b3 c3 z3
    intro σ g
    have h := congrArg σ e
    simp only [map_add,map_intCast,map_zero,
      g.blends b5 (by decide) c5,
      g.blends b1 (by decide) c1,
      g.blends b2 (by decide) c2,
      g.blends b4 (by decide) c4] at h
    linear_combination h - e
  rw [a3,zero_blend,zero_add] at e
  have a5 : c5 = 0 := by
    apply funext
    apply test5.isolate p11 b5 c5 z5
    intro σ g
    have h := congrArg σ e
    simp only [map_add,map_intCast,map_zero,
      g.blends b1 (by decide) c1,
      g.blends b2 (by decide) c2,
      g.blends b4 (by decide) c4] at h
    linear_combination h - e
  rw [a5,zero_blend,zero_add] at e
  have a1 : c1 = 0 := by
    apply funext
    apply test1.isolate p19 b1 c1 z1
    intro σ g
    have h := congrArg σ e
    simp only [map_add,map_intCast,map_zero,
      g.blends b2 (by decide) c2,
      g.blends b4 (by decide) c4] at h
    linear_combination h - e
  rw [a1,zero_blend,zero_add] at e
  have a2 : c2 = 0 := by
    apply funext
    apply test2.isolate p19 b2 c2 z2
    intro σ g
    have h := congrArg σ e
    simp only [map_add,map_intCast,map_zero,
      g.blends b4 (by decide) c4] at h
    linear_combination h - e
  rw [a2,zero_blend,zero_add] at e
  have a4 : c4 = 0 := by
    apply funext
    apply test4.isolate p7 b4 c4 z4
    intro σ g
    have h := congrArg σ e
    simp only [map_add,map_intCast,map_zero] at h
    linear_combination h - e
  rw [a4,zero_blend,zero_add] at e
  exact ⟨a0,a1,a2,a3,a4,a5,Int.cast_eq_zero (α:=S) |>.mp e⟩

end ClockNetwork.Arithmetic
