import Frontiers.path_capacity.extensions.RemoteOptimum

/-! Mixed signals along a single unitary orbit. The date law conditional on either answer is an arbitrary Borel probability measure. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

/-- The same density matrix starts every run. The clock records its
energy populations, not a promise of purity or of nondegenerate energy. -/
structure Orbit (C : Clock d) where
  init : CMat (Fin d)
  ps : init.PosSemidef
  diag : ∀ i, init i i = (C.p i : ℂ)

namespace Orbit
variable {C : Clock d} (R : Orbit C)

def state (t : Interval) := C.propagator t.val * R.init * (C.propagator t.val)ᴴ

theorem cell (t : Interval) (i j) :
    R.state t i j = R.init i j * wave ((C.energy i - C.energy j)*t.val) := by
  simp only [state,Clock.propagator,diagonal_conjTranspose,mul_diagonal,diagonal_mul,
    sub_mul,← wave_difference,Pi.star_apply]
  ring

theorem same {i j} (h : C.energy i = C.energy j) (t : Interval) :
    R.state t i j = R.init i j := by
  simp [cell,h,wave]

def path : Source Interval d where
  state := R.state
  ps t := R.ps.mul_mul_conjTranspose_same _
  tr t := by simp [trace,diag_apply,R.same rfl,R.diag,← Complex.ofReal_sum,C.total]
  regular := by
    apply continuous_matrix
    intro i j
    simp only [cell,wave]
    fun_prop

variable (μ : Measure Interval)

def avg := R.path.average μ

theorem avg_cell (i j) :
    R.avg μ i j = R.init i j * ∫ t : Interval, wave ((C.energy i - C.energy j)*t.val) ∂μ := by
  simp only [avg,Source.average,path,Matrix.of_apply,R.cell,integral_const_mul]

variable [IsProbabilityMeasure μ]

theorem kept {i j} (h : C.energy i = C.energy j) :
    R.avg μ i j = R.init i j := by
  simp [avg_cell,h,wave]

theorem population (i) : R.avg μ i i = (C.p i : ℂ) :=
  (R.kept μ rfl).trans (R.diag i)

theorem positive : (R.avg μ).PosSemidef := by
  have u := integral_ps μ R.path.state Set.univ R.path.regular R.path.ps
  simpa only [avg,Source.average,weight,Measure.restrict_univ] using u

theorem normalized : (R.avg μ).trace = 1 := by
  simp [trace,diag_apply,R.population,← Complex.ofReal_sum,C.total]

end Orbit

end
end DateBit
