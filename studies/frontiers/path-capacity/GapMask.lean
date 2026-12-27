import Frontiers.path_capacity.extensions.BinaryScore

/-! Attenuate a binary observable by the sum of two energy distances. The cost is controlled after taking the trace against a stationary mean, including all degenerate blocks. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

variable (y : Fin d → ℝ) (A : CMat (Fin d))

def coeff (i j : Fin d) := π / max π (y i+y j)
def masked := Matrix.of fun i j => (coeff y i j : ℂ)*A i j
def extra := Matrix.of fun i j => (Real.sqrt (1 - coeff y i j ^ 2) : ℂ)*A i j
def radius := diagonal fun i => (y i : ℂ)

theorem coeff_swap (i j) : coeff y i j = coeff y j i := by
  unfold coeff
  rw [add_comm]

theorem coeff_sq (i j) : coeff y i j ^ 2 ≤ 1 := by
  have p := le_max_left π (y i+y j)
  have v := lt_of_lt_of_le pi_pos p
  exact pow_le_one₀ (div_nonneg pi_pos.le v.le) ((div_le_one v).mpr p)

theorem masked_star (h : A.IsHermitian) : (masked y A).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp only [masked,Matrix.of_apply,Complex.star_def,map_mul,Complex.conj_ofReal]
  rw [coeff_swap y j i]
  exact congrArg (fun z => (coeff y i j : ℂ)*z) (h.apply i j)

theorem extra_star (h : A.IsHermitian) : (extra y A).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp only [extra,Matrix.of_apply,Complex.star_def,map_mul,Complex.conj_ofReal]
  rw [coeff_swap y j i]
  exact congrArg (fun z => (Real.sqrt (1 - coeff y i j ^ 2) : ℂ)*z) (h.apply i j)

theorem radius_star : (radius y).IsHermitian := by
  simp [Matrix.IsHermitian,radius,diagonal_conjTranspose]

/-- The missing squared weight is restored entry by entry inside every
equal-radius block. The mask need not preserve the operator norm. -/
theorem restore (i j) (h : y i = y j) :
    (masked y A * masked y A + extra y A * extra y A) i j = (A*A) i j := by
  simp only [Matrix.add_apply,Matrix.mul_apply,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  have e : coeff y l j = coeff y i l := by
    rw [coeff_swap]
    simp [coeff,h]
  have m : (↑(Real.sqrt (1 - coeff y i l ^ 2)) : ℂ)^2 = 1 - (coeff y i l : ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr (coeff_sq y i l))
  simp only [masked,extra,Matrix.of_apply,e]
  linear_combination A i l*A l j*m

end
end DateBit
