import ModularTime.DriftProduct

noncomputable section
namespace ModularTime.Drift
open ContinuousLinearMap

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Copy
variable {W : Copy V H} {U : ℝ → H →L[ℝ] H} {T : ℝ → V →L[ℝ] V}
variable {h a e : ℝ}

structure Clock (U : ℝ → H →L[ℝ] H) : Prop where
  short : ∀ t, ‖U t‖ ≤ 1
  zero : U 0 = 1
  product : ∀ s t, U (s+t) = U s * U t

variable (A : Clock U) (B : Clock T)
include A B

theorem triangle (s t : ℝ) :
    ‖W.out (U (s+t)) (T (s+t))‖ ≤ ‖W.out (U s) (T s)‖+‖W.out (U t) (T t)‖ := by
  have x := (opNorm_comp_le (W.out (U s) (T s)) (T t)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (B.short t))
  have y := (opNorm_comp_le (U s) (W.out (U t) (T t))).trans
    (mul_le_of_le_one_left (norm_nonneg _) (A.short s))
  rw [A.product,B.product]
  simpa only [out,mul_def,comp_sub,sub_comp,comp_assoc,sub_add_sub_cancel'] using
    norm_add_le_of_le x y

theorem reverse_step (s : ℝ) :
    ‖W.out (U (-s)) (T (-s))‖ ≤ ‖W.out (U s) (T s)‖ := by
  have q : (U (-s)).comp ((W.out (U s) (T s)).comp (T (-s))) =
      -(W.out (U (-s)) (T (-s))) := by
    have uw := A.product (-s) s
    have tw := B.product s (-s)
    rw [neg_add_cancel,A.zero,mul_def,one_def] at uw
    rw [add_neg_cancel,B.zero,mul_def,one_def] at tw
    rw [out,sub_comp,comp_assoc,comp_assoc,← tw,comp_id,comp_sub,
       ← comp_assoc,← uw,id_comp,out,neg_sub]
  have x := (opNorm_comp_le (U (-s)) ((W.out (U s) (T s)).comp (T (-s)))).trans
    (mul_le_of_le_one_left (norm_nonneg _) (A.short _))
  rw [q,norm_neg] at x
  exact x.trans ((opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (B.short _)))

theorem displacement (c : Continuous (fun t => ‖W.out (U t) (T t)‖)) :
    RandomDelay.Displacement (fun t => ‖W.out (U t) (T t)‖) where
  cont := c
  pos _ := norm_nonneg _
  zero := by simp only [A.zero,B.zero,out,one_def,id_comp,comp_id,sub_self,norm_zero]
  even t := le_antisymm (reverse_step A B t)
    (by simpa only [neg_neg] using reverse_step (W:=W) A B (-t))
  add := triangle A B

open MeasureTheory

theorem uniform (c : Continuous (fun t => ‖W.out (U t) (T t)‖)) (ha : 0 ≤ a) (p : 0 < h)
    (score : 4 * ∫ t in -h..h, ‖W.out (U t) (T t)‖^2 ≤ h*a^2) (t : ℝ) :
    ‖W.out (U t) (T t)‖ ≤ (1+|t|/h)*a := by
  have u := (displacement A B c).uniform p t
  have v := mul_le_mul_of_nonneg_left score (sq_nonneg (1+|t|/h))
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ p
  linarith

end Copy
end ModularTime.Drift

