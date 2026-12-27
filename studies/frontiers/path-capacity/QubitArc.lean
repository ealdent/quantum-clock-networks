import Frontiers.path_capacity.extensions.PathTickets

/-! A shortest qubit arc with a prescribed lower bound on the noise.
The extra (height) coordinate may vary even though it agrees at the ends. -/
namespace PathMoments
open Real Matrix SignalInfo SignalRead MeasureTheory Finset PathCode PathQubit
open scoped MatrixOrder ComplexOrder RealInnerProductSpace
noncomputable section

def start : Interval := ⟨0,le_rfl,zero_le_one⟩
def middle : Interval := ⟨1/2,by constructor <;> norm_num⟩
def finish : Interval := ⟨1,zero_le_one,le_rfl⟩
def ends : Fin 2 → Interval := ![start,finish]

structure Tilt where
  θ : ℝ
  lo : 0 ≤ θ
  hi : θ ≤ π/2
  k : ℝ
  h : ℝ
  hemi : 0 ≤ h
  unit : k^2+h^2=1

namespace Tilt
variable (A : Tilt)

def a (t : Interval) := (2*t.val-1)*A.θ

theorem inside (t : Interval) : |A.a t| ≤ A.θ := by
  rw [a,abs_mul,abs_of_nonneg A.lo]
  exact mul_le_of_le_one_left A.lo (abs_le.mpr (by
    constructor <;> linarith [t.property.1,t.property.2]))

theorem projected (t : Interval) : cos A.θ ≤ cos (A.a t) := by
  rw [← cos_abs (A.a t)]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [A.hi,pi_pos]) (A.inside t)

theorem norm (u : ℝ) : sin u ^ 2 + (A.k*cos u)^2 + (A.h*cos u)^2 = 1 := by
  rw [mul_pow,mul_pow,add_assoc,← add_mul,A.unit,one_mul,sin_sq_add_cos_sq]

def path : Source Interval 2 where
  state t := point (sin (A.a t)) (A.k * cos (A.a t))
  ps t := point_pos (by linarith [A.norm (A.a t),sq_nonneg (A.h * cos (A.a t))])
  tr _ := point_trace _ _
  regular := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [point,a] <;> fun_prop

theorem altitude (t : Interval) : height (A.path.state t) = A.h * cos (A.a t) :=
  point_height (mul_nonneg A.hemi ((cos_floor A.lo A.hi).trans (A.projected t))) (A.norm _)

theorem minimum (t : Interval) : A.h * cos A.θ ≤ height (A.path.state t) := by
  rw [A.altitude]
  exact mul_le_mul_of_nonneg_left (A.projected t) A.hemi

theorem low (i : Fin 2) : height (A.path.state (ends i)) = A.h * cos A.θ := by
  rw [A.altitude]
  fin_cases i <;> norm_num [a,ends,start,finish]

theorem inner (x y : Interval) :
    ⟪lift (A.path.state x),lift (A.path.state y)⟫ = cos (A.a y - A.a x) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,lift,Fin.sum_univ_four]
  simp [A.altitude]
  simp [path,point,Real.cos_sub,-Complex.ofReal_cos,-Complex.ofReal_sin]
  linear_combination cos (A.a x) * cos (A.a y) * A.unit

end Tilt
end
end PathMoments
