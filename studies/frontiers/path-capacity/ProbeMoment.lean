import Frontiers.path_capacity.extensions.GapProbe

/-! The energy-gap multiplier need not be a contraction in operator norm. Its second moment never increases against a stationary state. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead

variable (C : Clock d) (A : CMat (Fin d))

theorem probe_block (i j) (h : C.energy i = C.energy j) :
    (probe C A*probe C A + remainder C A*remainder C A) i j = (A*A) i j := by
  simp only [Matrix.add_apply,Matrix.mul_apply,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  let x := C.energy i-C.energy l
  have e : taper (C.energy l-C.energy j) = -taper x := by
    rw [← h,← neg_sub (C.energy i),odd]
  have m : (↑(Real.sqrt (1-taper x^2)):ℂ)^2 = 1 - (taper x:ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr (small x))
  simp only [probe,remainder,Matrix.of_apply,e,neg_sq,Complex.ofReal_neg]
  unfold x at *
  linear_combination (A i l*A l j)*m -
    ((taper (C.energy i-C.energy l):ℂ)^2*A i l*A l j)*Complex.I_sq

theorem probe_cost (a : A.IsHermitian) {P : CMat (Fin d)} (p : P.PosSemidef) (h : C.quiet P) :
    value (probe C A*probe C A) P ≤ value (A*A) P := by
  have m : value (probe C A*probe C A + remainder C A*remainder C A) P =
      value (A*A) P := by
    apply inside
    intro i j k
    exact probe_block C A i j (Classical.byContradiction (fun t => k (h j i (Ne.symm t))))
  have q := posSemidef_conjTranspose_mul_self (remainder C A)
  rw [(remainder_star C A a).eq] at q
  rw [← m]
  unfold value
  rw [add_mul,trace_add,Complex.add_re]
  exact le_add_of_nonneg_right (product p q)

end
end DateBit
