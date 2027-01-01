import ClockFlow.CompareReach

/-! Statistical distance available with the true label cannot exceed
one. It reaches one exactly when the two exact errors add to one. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {e f x y : ℝ}

theorem separation_square (h : e ∈ Set.Icc (0:ℝ) 1) (k : f ∈ Set.Icc (0:ℝ) 1) :
    separation e f^2+(Real.sqrt (1-e)*Real.sqrt (1-f)-Real.sqrt e*Real.sqrt f)^2=1 := by
  have a := Real.sq_sqrt h.1
  have b := Real.sq_sqrt k.1
  have u := Real.sq_sqrt (sub_nonneg.mpr h.2)
  have v := Real.sq_sqrt (sub_nonneg.mpr k.2)
  unfold separation
  ring_nf
  rw [a,b,u,v]
  ring

theorem at_most (h : e ∈ Set.Icc (0:ℝ) 1) (k : f ∈ Set.Icc (0:ℝ) 1) :
    separation e f ≤ 1 := by
  nlinarith only [separation_square h k,
    sq_nonneg (Real.sqrt (1-e)*Real.sqrt (1-f)-Real.sqrt e*Real.sqrt f)]

theorem perfectly_separable (h : e ∈ Set.Icc (0:ℝ) 1) (k : f ∈ Set.Icc (0:ℝ) 1) :
    separation e f=1 ↔ e+f=1 := by
  constructor
  · intro t
    have y := separation_square h k
    rw [t,one_pow,add_eq_left,sq_eq_zero_iff,sub_eq_zero] at y
    have v := congrArg (fun x : ℝ => x^2) y
    dsimp at v
    rw [mul_pow,mul_pow,Real.sq_sqrt h.1,Real.sq_sqrt k.1,
      Real.sq_sqrt (sub_nonneg.mpr h.2),Real.sq_sqrt (sub_nonneg.mpr k.2)] at v
    nlinarith
  intro a
  rw [separation,show 1-f=e by linarith,show 1-e=f by linarith,
    Real.mul_self_sqrt h.1,Real.mul_self_sqrt k.1,a]

theorem below_sum (h : e ∈ Set.Icc (0:ℝ) 1)
    (t : e+f≤1) :
    0 ≤ Real.sqrt (1-e)*Real.sqrt (1-f)-Real.sqrt e*Real.sqrt f := by
  rw [sub_nonneg,← Real.sqrt_mul h.1,← Real.sqrt_mul (sub_nonneg.mpr h.2)]
  apply Real.sqrt_le_sqrt
  nlinarith

theorem increase (h : e ∈ Set.Icc (0:ℝ) 1) (k : f ∈ Set.Icc (0:ℝ) 1)
    (p : e ≤ x) (q : f ≤ y) (t : x+y ≤ 1) :
    separation e f ≤ separation x y := by
  have a : x ∈ Set.Icc (0:ℝ) 1 := ⟨h.1.trans p,by linarith [k.1]⟩
  have b : y ∈ Set.Icc (0:ℝ) 1 := ⟨k.1.trans q,by linarith [h.1]⟩
  have m := sub_le_sub (mul_le_mul (Real.sqrt_le_sqrt (sub_le_sub_left p (1:ℝ)))
    (Real.sqrt_le_sqrt (sub_le_sub_left q (1:ℝ))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_le_mul (Real.sqrt_le_sqrt p) (Real.sqrt_le_sqrt q)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  apply le_of_sq_le_sq _ (by unfold separation; positivity)
  nlinarith only [separation_square h k,separation_square a b,sq_le_sq₀
    (below_sum a t) ((below_sum a t).trans m) |>.mpr m]

end ClockFlow.Recall
