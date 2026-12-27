import Frontiers.path_capacity.extensions.BestFraction
import Frontiers.path_capacity.extensions.ExactDates

/-! A necessary two-frequency test for retaining a prescribed fraction of a pure orbit. The full residual may impose stronger constraints. -/
namespace ChosenDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead DateBit

variable {C : Clock d} {μ : Measure Interval} [IsProbabilityMeasure μ] {q : ℝ}

theorem cell (C : Clock d) (μ : Measure Interval) (a b : C.active) :
    screen C μ Set.univ a b = phase μ (b.val-a.val) := by
  simp only [screen,weight,density,Matrix.of_apply,Measure.restrict_univ,phase]

theorem diagonal (C : Clock d) (μ : Measure Interval) [IsProbabilityMeasure μ]
    (a : C.active) : screen C μ Set.univ a a = 1 := by
  simp [cell,phase,wave]

theorem quadratic {A : CMat C.active} (h : A.PosSemidef)
    {a b : C.active} {z : ℂ} (hz : star z * z = 1) :
    0 ≤ (A a a + A b b).re + 2*(z*A a b).re := by
  have p := h.submatrix ![a,b]
  have u := (Complex.nonneg_iff.mp (p.2 ![1,z])).1
  simp only [dotProduct,mulVec,Fin.sum_univ_two,Matrix.submatrix_apply,Pi.star_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,star_one,one_mul,mul_one] at u
  have e : A a a + A a b * z + star z * (A b a + A b b * z) =
      A a a + A b b + (z*A a b + star (z*A a b)) := by
    rw [StarMul.star_mul,h.1.apply b a]
    linear_combination A b b * hz
  rw [e] at u
  simp only [Complex.add_re,Complex.star_def,Complex.conj_re] at u
  rw [Complex.add_re]
  linarith only [u]

theorem pair (h : possibleAt C μ q) {a b : C.active} (n : a ≠ b) (t : ℝ) :
    q * (1+(wave t * phase μ (b.val-a.val)).re) ≤ 1 := by
  have g := (filter_iff.mp h).2
  have u := quadratic (a:=a) (b:=b) g (phase_unit t)
  simp only [Matrix.sub_apply,Matrix.one_apply,Matrix.smul_apply,ite_true,if_neg n,
    diagonal,cell,Complex.real_smul,mul_one,zero_sub] at u
  rw [mul_neg,← mul_assoc,mul_comm (wave t),mul_assoc] at u
  simp only [Complex.add_re,Complex.sub_re,Complex.neg_re,Complex.one_re,
    Complex.re_ofReal_mul,Complex.ofReal_re] at u
  linarith only [u]

end
end ChosenDate
