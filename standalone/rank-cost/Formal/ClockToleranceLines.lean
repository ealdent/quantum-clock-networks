import Formal.ClockToleranceDifference

/-!
On each input line the trial probabilities have one
exceptional value and a common value elsewhere. This
determines all four types of output.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {d : ℕ} [NeZero d]

theorem at_special (f : ZMod d → ℝ) (x : ZMod d) (a b : ℝ)
    (h : f x=a) (k : ∀ j ∈ rest x, f j=b) (u : ZMod d → ℂ) :
    ∑ z, ((f z-f x:ℝ):ℂ)*u z = -((a-b:ℝ):ℂ) * ∑ z ∈ rest x, u z := by
  rw [← add_sum_erase _ _ (mem_univ x),sub_self,Complex.ofReal_zero,zero_mul,zero_add,mul_sum]
  exact sum_congr rfl fun i hi => by rw [h,k i hi,← neg_sub a b,Complex.ofReal_neg]

theorem at_other (f : ZMod d → ℝ) (x i : ZMod d) (a b : ℝ)
    (h : f x=a) (k : ∀ j ∈ rest x, f j=b) (u : ZMod d → ℂ) (g : i ∈ rest x) :
    ∑ z, ((f z-f i:ℝ):ℂ)*u z = ((a-b:ℝ):ℂ)*u x := by
  rw [sum_eq_single x,h,k i g]
  · intro j _ l
    rw [k _ (in_rest.mpr l),k _ g,sub_self,Complex.ofReal_zero,zero_mul]
  simp

variable (S : Scheme (n d)) (p : Choice d)
omit [NeZero d] in
theorem hit_case : answerOf S p (p.1,p.2) = S.hit := if_pos rfl
theorem a_case (i : ZMod d) (h : i ∈ rest p.1) : answerOf S p (i,p.2) = S.near := by
  simp [answerOf,adjacent,Prod.ext_iff,in_rest.mp h]
theorem b_case (j : ZMod d) (h : j ∈ rest p.2) : answerOf S p (p.1,j) = S.near := by
  simp [answerOf,adjacent,Prod.ext_iff,in_rest.mp h]
theorem far_case (i j : ZMod d) (h : i ∈ rest p.1) (k : j ∈ rest p.2) :
    answerOf S p (i,j) = S.far := by
  simp [answerOf,adjacent,Prod.ext_iff,in_rest.mp h,in_rest.mp k]

end ClockNetwork.Tolerance
