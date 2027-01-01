import ClockFlow.Rotary
import Mathlib.Tactic.Module

/-! Apply the two rows to an arbitrary orthogonal operator. The
recurrence preserves energy without any spectral assumptions. -/
noncomputable section
namespace ClockFlow.FiniteSignal
open Real Finset Arrow
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V : E ≃ₗᵢ[ℝ] E} {a b : E} {t : ℝ} {j k m : ℕ}

def applyRow (V : E ≃ₗᵢ[ℝ] E) (a : E) (j : ℕ) (r : ℝ) (v : ℕ → ℝ) :=
  r • a + ∑ k ∈ range j, v k • tick V k (a-V a)

variable (V a t j)
def X := applyRow V a j (cos (angles t j)) fun k => (line t j k).1
def Y := applyRow V a j (sin (angles t j)) fun k => (line t j k).2

theorem holdX :
    X V a t j = applyRow V a (j+1) (cos (angles t j)) fun k => (line t j k).1 := by
  simp [X,applyRow,sum_range_succ,vanish (le_refl j)]

theorem moveY :
    V (Y V a t j) =
      applyRow V a (j+1) (sin (angles t j)) (charge (sin (angles t j)) (line t j)) := by
  unfold Y applyRow
  rw [sum_range_succ' (n := j) (f := fun k => charge (sin (angles t j)) (line t j) k •
       tick V (k:ℤ) (a-V a)),map_add,map_smul,map_sum]
  have m (x : E) (k : ℕ) : tick V ((k:ℤ)+1) x = V (tick V k x) := by
    rw [add_comm,join,tick,zpow_one]
  simp only [charge,Nat.cast_add,Nat.cast_one,Nat.cast_zero,origin,map_smul,m]
  module

theorem stepX :
    X V a t (j+1) = cos t • X V a t j - sin t • V (Y V a t j) := by
  rw [holdX V a t j,moveY]
  have f : angles t (j+1)=angles t j+t := by simp [angles]; ring
  simp only [X,applyRow,line,rot,f,cos_add,sub_smul,mul_smul,sum_sub_distrib,← Finset.smul_sum]
  module

theorem stepY :
    Y V a t (j+1) = sin t • X V a t j + cos t • V (Y V a t j) := by
  rw [holdX V a t j,moveY]
  have f : angles t (j+1)=angles t j+t := by simp [angles]; ring
  simp only [Y,applyRow,line,rot,f,sin_add,add_smul,mul_smul,sum_add_distrib,← Finset.smul_sum]
  module

theorem conservation (x y : E) (t : ℝ) :
    ‖cos t • x - sin t • y‖ ^ 2 + ‖sin t • x + cos t • y‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [norm_sub_sq_real,norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,
    sq_abs,real_inner_smul_left,real_inner_smul_right]
  linear_combination (‖x‖^2+‖y‖^2)*sin_sq_add_cos_sq t

theorem energy :
    ‖X V a t j‖ ^ 2 + ‖Y V a t j‖ ^ 2 = ‖a‖ ^ 2 := by
  induction j with
  | zero =>
    simpa [X,Y,applyRow,angles] using conservation a 0 t
  | succ j ih =>
    rw [stepX,stepY,conservation,V.norm_map,ih]

end ClockFlow.FiniteSignal
