import ModularTime.TwoLoops

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

open Matrix

theorem equations {A : Pair} {y : ℂ} (e : Commute A (crossed y)) :
    (1/4-y/3)*A 0 1 = (1/12+y/9)*A 1 0 ∧
    (1/12+y/9)*(A 0 0-A 1 1) = (13/18)*A 0 1 := by
  have l := congrArg (fun B : Pair => B 0 0) e.eq
  have r := congrArg (fun B : Pair => B 0 1) e.eq
  simp [Matrix.mul_apply,Fin.sum_univ_two,crossed] at l r
  exact ⟨by linear_combination l,by linear_combination r⟩

/-- A single fixed reading, together with the loops to two
neighbours, leaves only a scalar on that reading. -/
theorem fixed_fiber {A : Pair} (p : Commute A (loop 1)) (n : Commute A (loop (-1))) :
    ∃ c : ℂ, A = c • (1:Pair) := by
  rw [loops.1] at p
  rw [loops.2] at n
  obtain ⟨l,r⟩ := equations p
  obtain ⟨u,v⟩ := equations n
  have b : A 0 1 = 0 := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination Complex.I * (l+u) - (3/4) * (l-u)
  have c : A 1 0 = 0 := by linear_combination 3*b - 6*(l+u)
  have d : A 1 1 = A 0 0 := by linear_combination -6 * (r+v) - (26/3) * b
  refine ⟨A 0 0,?_⟩
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [b,c,d]

theorem nonsingular (t : ℝ) : (transfer t).det ≠ 0 := by
  rw [area]
  exact div_ne_zero (nonzero _) (pow_ne_zero _ (nonzero _))

end ModularTime.RayModel
end
