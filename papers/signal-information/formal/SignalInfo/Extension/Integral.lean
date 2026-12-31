import SignalInfo.Extension.Relative

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open Set
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The scalar part is reusable for any finite stochastic comparison
satisfying the displayed quadratic bounds. -/
theorem compareCorners (x y w : I → ℝ) (a b v : J → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hs : ∀ i, y i = 0 → w i*x i = 0)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hs' : ∀ j, b j = 0 → v j * a j = 0)
    (bound : ∀ t ∈ Ioo (0:ℝ) 1, (∑ j, v j * rate (a j) (b j) t) ≤
      ∑ i, w i * rate (x i) (y i) t)
    : (∑ j, v j * (rel (a j) (b j) - a j + b j)) ≤
      ∑ i, w i * (rel (x i) (y i) - x i + y i) := by
  let f := fun t => (∑ i, w i * curve (x i) (y i) t) - ∑ j, v j * curve (a j) (b j) t
  have c : ContinuousOn f (Icc 0 1) := by
    apply ContinuousOn.sub
    · exact continuousOn_finset_sum _ (fun i _ => curve_cont (hx i) (hy i) (hs i))
    · apply continuousOn_finset_sum
      intro j _
      exact curve_cont (ha j) (hb j) (hs' j)
  have d {t} (ht : t ∈ interior (Icc (0:ℝ) 1)) : HasDerivAt f
      ((1-t) * ((∑ i, w i * rate (x i) (y i) t) - ∑ j, v j * rate (a j) (b j) t)) t := by
    rw [interior_Icc] at ht
    have h₁ := HasDerivAt.sum (u := univ) fun i _ =>
      (curve_deriv (hx i) (hy i) ht).const_mul (w i)
    have h₂ := HasDerivAt.sum (u := univ) fun j _ => (curve_deriv (ha j) (hb j) ht).const_mul (v j)
    convert h₁.sub h₂ using 1
    · ext
      simp only [f,Pi.sub_apply,Finset.sum_apply]
    · simp only [mul_sub,mul_sum,mul_left_comm (1-t)]
  have m := monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) 1) c
    (fun _ ht => (d ht).differentiableAt.differentiableWithinAt)
    (by
      intro u hu
      rw [(d hu).deriv]
      rw [interior_Icc] at hu
      exact mul_nonneg (sub_nonneg.mpr hu.2.le) (sub_nonneg.mpr (bound _ hu)))
  have q := m (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp_rw [← curve_diff]
  simp only [mul_sub,sum_sub_distrib]
  unfold f at q
  linarith

end SignalRead.Extension
