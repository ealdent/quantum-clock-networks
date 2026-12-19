import Formal.ClockPayloadAxes

/-!
Collect the four product correlations into one half-score. A missing
copy contributes the sender's first setting. A present copy contributes
one interference term and one diagonal term, with their actual signs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Fresh
open Token Circle Program Records

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
open Bell Readout
variable (i : ZMod n) (v : Axes) (u : Psi n q) (z : Basis n q)

def term : ℂ :=
  if copied i z.2 then
    v.c * (if priorCopy i z.2 then u (readFlip i (sendFlip i z)) else u (readFlip i z)) +
      v.s * (polarity (sent z.2 i) * polarity (slot z.2 (i+1) i) : ℝ) * u z
  else if priorCopy i z.2 then u (sendFlip i z) else u z

def productAt (l r : Bool) := (left i l).op ((right i v r).op u) z

omit [NeZero q] in
theorem half_operator :
    productAt i v u z false false + productAt i v u z false true +
    productAt i v u z true false - productAt i v u z true true = 2 * term i v u z := by
  have k : copied i (sendFlip i z).2 ↔ copied i z.2 := by simp [copied,sendFlip]
  have p : slot (sendFlip i z).2 (i+1) i = slot z.2 (i+1) i := invert_slot ..
  simp only [productAt,Bell.Block.value,left,right,k,p,term,Bell.sign,
    Bool.false_eq_true,if_false,if_true]
  by_cases a : copied i z.2 <;> by_cases b : priorCopy i z.2 <;>
    simp only [a,b,if_true,if_false,Complex.ofReal_neg,Complex.ofReal_one,
      Complex.ofReal_zero,Complex.ofReal_mul] <;> ring

theorem score_eq :
    Bell.score (setup i v) u = 2 * ∑ z, (conj (u z) * term i v u z).re := by
  have k (l r : Bool) : corr (setup i v) u l r =
      ∑ z, (conj (u z) * productAt i v u z l r).re := by
    rw [corr,Bell.avg,dot,Complex.re_sum]; rfl
  rw [Bell.score,chsh,k,k,k,k,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← Complex.add_re,← Complex.add_re,← Complex.sub_re,← mul_add,← mul_add,
    ← mul_sub,half_operator,mul_left_comm,Complex.mul_re]
  simp

end ClockNetwork.Fresh
