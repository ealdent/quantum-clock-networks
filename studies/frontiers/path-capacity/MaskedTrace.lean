import Frontiers.path_capacity.extensions.GapMask

/-! Compare the second moment in the stationary mean and recover the signed date signal from the anticommutator. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

variable {B C P S : CMat (Fin d)}

theorem inside (h : ∀ i j, P j i ≠ 0 → B i j = C i j) :
    value B P = value C P := by
  unfold value
  congr 1
  simp only [trace,diag_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases k : P j i = 0
  · rw [k,mul_zero,mul_zero]
  rw [h i j k]

variable (y : Fin d → ℝ) (A : CMat (Fin d))

theorem masked_cost (a : A.IsHermitian) (s : S.PosSemidef)
    (h : ∀ i j, S j i ≠ 0 → y i = y j) :
    value (masked y A * masked y A) S ≤ value (A*A) S := by
  have e : value (masked y A * masked y A + extra y A * extra y A) S =
      value (A*A) S := inside (fun i j hi => restore y A i j (h i j hi))
  have p := posSemidef_conjTranspose_mul_self (extra y A)
  rw [(extra_star y A a).eq] at p
  rw [← e]
  unfold value
  rw [add_mul,trace_add,Complex.add_re]
  exact le_add_of_nonneg_right (product s p)

theorem masked_value (h : ∀ i j, P j i ≠ 0 → π ≤ y i + y j) :
    value (radius y * masked y A + masked y A * radius y) P = π * value A P := by
  have m : value (radius y * masked y A + masked y A * radius y) P = value (π • A) P := by
    apply inside
    intro i j k
    have b := h i j k
    have e : ((y i:ℂ) + y j) * (coeff y i j : ℂ) = ↑π := by
      have r : (y i + y j) * coeff y i j = π := by
        rw [coeff,max_eq_right b,mul_div_cancel₀ _ (pi_pos.trans_le b).ne']
      exact_mod_cast r
    simp only [radius,Matrix.add_apply,diagonal_mul,mul_diagonal,masked,Matrix.of_apply,
      Matrix.smul_apply,Complex.real_smul]
    linear_combination A i j*e
  rw [m]
  simp only [value,smul_mul_assoc,trace_smul,Complex.smul_re,smul_eq_mul]

end
end DateBit
