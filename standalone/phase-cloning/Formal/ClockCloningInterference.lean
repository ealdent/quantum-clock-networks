import Formal.ClockCloningChoi

/-!
When the two middle inputs are distinct, tracing out a common output pair tests exactly the off-diagonal shift coefficient. Its multiplier is strictly positive.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

namespace Unique

def centralPair (j k : ZMod d) := j.val + k.val = (center d).val + (upper d).val

omit [NeZero d] in
theorem match_iff (i j k : ZMod d) (b : Bool) :
    label i j k = shiftAt d b ↔ j.val + k.val = i.val + (tag d b).val := by
  rw [Subtype.ext_iff]
  change charge i j k = charge (0:ZMod d) 0 (tag d b) ↔ _
  rw [charge,charge,ZMod.val_zero]
  omega

def overlap (a : ℝ) (j k : ZMod d) : ℝ := if centralPair j k then
  perEntry a (upper d - j) * perEntry a (center d - j) else 0

theorem overlap_pos (h : 0 ≤ a) : 0 < ∑ k : ZMod d, ∑ j, overlap a j k := by
  have n (j k : ZMod d) : 0 ≤ overlap a j k := by
    rw [overlap]
    split
    · exact (mul_pos (entry_pos h _) (entry_pos h _)).le
    exact le_rfl
  apply sum_pos' (fun k _ => sum_nonneg fun j _ => n j k)
  refine ⟨upper d,mem_univ _,sum_pos' (fun j _ => n j _) ⟨center d,mem_univ _,?_⟩⟩
  rw [overlap,if_pos (show centralPair (center d) (upper d) from rfl)]
  exact mul_pos (entry_pos h _) (entry_pos h _)

variable {F : J → Matrix3 d}

theorem cross (h : 0 ≤ a) (e : Line F a) (v : center d ≠ upper d) (j k : ZMod d) :
    choi F (upper d) j k (center d) j k =
      coefficients F a (shiftAt d false) (shiftAt d true) * ↑(overlap a j k) := by
  rw [factorization h e,overlap]
  split
  next q =>
    unfold centralPair at q
    rw [(match_iff _ _ _ false).mpr (q.trans (Nat.add_comm _ _)),
      (match_iff _ _ _ true).mpr q]
  next q =>
    rw [Complex.ofReal_zero,mul_zero]
    apply mul_eq_zero_of_left
    by_contra! t
    obtain ⟨r,s⟩ := supported h e _ _ t
    simp only [match_iff,tag,Bool.false_eq_true,if_false,if_true] at r s
    have u : (center d).val ≠ (upper d).val := fun z => v (ZMod.val_injective d z)
    exact q (by unfold centralPair;omega)

theorem independent (h : 0 ≤ a) (g : Optimal F a) (v : center d ≠ upper d) :
    coefficients F a (shiftAt d false) (shiftAt d true) = 0 := by
  obtain ⟨x,y⟩ := saturated h g
  have e := orthogonal g.contract (Ne.symm v) y x
  rw [trace_out] at e
  simp only [cross h (on_line h g) v,← mul_sum,← Complex.ofReal_sum] at e
  exact (mul_eq_zero.mp e).resolve_right (Complex.ofReal_ne_zero.mpr (overlap_pos h).ne')

end Unique

end ClockNetwork.Cloning
