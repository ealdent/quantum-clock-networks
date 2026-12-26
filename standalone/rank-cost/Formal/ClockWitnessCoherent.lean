import Formal.ClockWitnessMultiplicity

/-!
Vectors in different ordinary energy classes are orthogonal.
Within each class allow maximal interference. A row-sum
estimate costs at most the largest class size.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
variable (u : ZMod d → Y → ℂ) (q : ZMod d)

theorem real_cross (x y : Y → ℂ) : 2*(dot x y).re ≤ weight x + weight y := by
  have k := weight_nn (x-y)
  have p : (dot (x-y) (x-y)).re = weight (x-y) := by rw [dot_self,Complex.ofReal_re]
  rw [Selection.dot_sub_l,Selection.dot_sub_r,Selection.dot_sub_r,dot_self,dot_self,← dual x y,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re,
    Complex.conj_re] at p
  linarith

def allowed (i j : ZMod d) :=
  if shift i (i-q) = shift j (j-q) then weight (u i) else 0

theorem allowed_row (i : ZMod d) : ∑ j, allowed u q i j ≤ count q * weight (u i) := by
  rw [show (∑ j, allowed u q i j) = ∑ _ ∈ same q i, weight (u i)
    from (sum_filter _ _).symm,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast group_size q i) (weight_nn _)

theorem summed : (∑ i, ∑ j, allowed u q i j) ≤ count q * ∑ i, weight (u i) := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => allowed_row u q i

theorem gram : weight (∑ i, u i) = ∑ i, ∑ j, (dot (u i) (u j)).re := by
  have k : (∑ i, u i) = expand u (fun _ => 1) := by simp [expand_eq]
  have h := congrArg Complex.re (dot_self (∑ i, u i))
  rw [Complex.ofReal_re] at h
  conv_lhs at h => rw [k,left_sum]
  simpa only [map_one,one_mul,right_sum,Complex.re_sum] using h.symm

theorem coherent
    (h : ∀ i j, shift i (i-q) ≠ shift j (j-q) → dot (u i) (u j) = 0) :
    weight (∑ i, u i) ≤ count q * ∑ i, weight (u i) := by
  have r (i j) : 2*(dot (u i) (u j)).re ≤ allowed u q i j + allowed u q j i := by
    by_cases a : shift i (i-q) = shift j (j-q)
    · rw [allowed,allowed,if_pos a,if_pos a.symm];exact real_cross _ _
    simp [allowed,a,Ne.symm a,h i j a]
  have k := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => r i j
  simp only [← mul_sum,sum_add_distrib] at k
  rw [sum_comm (f:=fun i j => allowed u q j i),← gram] at k
  linarith only [k,summed u q]

end ClockNetwork.Witness
