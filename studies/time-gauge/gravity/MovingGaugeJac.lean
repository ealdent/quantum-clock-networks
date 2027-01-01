import MovingGaugeDet
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Paired finite-dimensional Gaussian Jacobians -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory
variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem paired_clm (b : OrthonormalBasis ι ℝ V) (A : V →L[ℝ] V) :
    1 - ∑ i, ‖A (b i)‖^2 ≤
      |(ContinuousLinearMap.id ℝ V + A).det| * |(ContinuousLinearMap.id ℝ V - A).det| := by
  classical
  let M := LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap
  have hm : hs M = ∑ i, ‖A (b i)‖^2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← b.sum_sq_norm_inner_right (A (b i))]
    simp only [M,LinearMap.toMatrix_apply,b.coe_toBasis_repr_apply,b.repr_apply_apply,
      Real.norm_eq_abs,sq_abs]
    rfl
  change _ ≤ |LinearMap.det (LinearMap.id + A.toLinearMap)| *
    |LinearMap.det (LinearMap.id - A.toLinearMap)|
  rw [← LinearMap.det_toMatrix b.toBasis,← LinearMap.det_toMatrix b.toBasis,
    map_add,map_sub,LinearMap.toMatrix_id,← hm]
  exact paired_det M

def density (c : ℝ) (x : V) : ℝ := c * Real.exp (-(‖x‖^2)/2)

omit [InnerProductSpace ℝ V] in
theorem density_nn {c : ℝ} (hc : 0 ≤ c) (x : V) : 0 ≤ density c x :=
  mul_nonneg hc (Real.exp_pos _).le

theorem density_pair (c : ℝ) (x y : V) :
    density c x ^ 2 = Real.exp (‖y‖^2) * (density c (x+y)*density c (x-y)) := by
  unfold density
  rw [mul_pow,← Real.exp_nat_mul, mul_mul_mul_comm c _ c, ← Real.exp_add,
    ← mul_assoc, mul_comm (Real.exp _),mul_assoc,← Real.exp_add]
  rw [sq c,norm_add_sq_real,norm_sub_sq_real]
  congr 2
  push_cast
  ring

/-- The L² estimate uses the cancellation between plus and minus perturbations.
Its constant is independent of the dimension. -/
def price (B d : ℝ) := Real.exp (B^2) / (1-d)

theorem price_pos (B : ℝ) {d : ℝ} (hd : d < 1) :
    0 < price B d := div_pos (Real.exp_pos _) (sub_pos.mpr hd)

theorem paired_kernel
    {B d c : ℝ} (hd : d < 1) (hc : 0 ≤ c)
    (x y : V) (A : V →L[ℝ] V) (hy : ‖y‖ ≤ B) (h : 1-d ≤
      |(ContinuousLinearMap.id ℝ V + A).det| * |(ContinuousLinearMap.id ℝ V - A).det|) :
    density c x ^ 2 ≤ price B d *
      (|(ContinuousLinearMap.id ℝ V + A).det| * density c (x+y)) *
      (|(ContinuousLinearMap.id ℝ V - A).det| * density c (x-y)) := by
  have hw : Real.exp (‖y‖^2) ≤ price B d *
      (|(ContinuousLinearMap.id ℝ V + A).det| * |(ContinuousLinearMap.id ℝ V - A).det|) :=
    calc
      _ ≤ Real.exp (B^2) := Real.exp_le_exp.mpr (pow_le_pow_left₀ (norm_nonneg _) hy _)
      _ = price B d * (1-d) := (div_mul_cancel₀ _ (sub_pos.mpr hd).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h (price_pos B hd).le
  rw [density_pair c x y]
  exact (mul_le_mul_of_nonneg_right hw
    (mul_nonneg (density_nn hc _) (density_nn hc _))).trans_eq (by ring)

theorem paired_young {u v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : u^2 ≤ v*w) (a t : ℝ) : 2*t*(u*a) ≤ v*a^2 + t^2*w := by
  have ht := mul_le_mul_of_nonneg_right h (sq_nonneg (a*t))
  have hs := sq_nonneg (v*a^2-t^2*w)
  have hj : (2*t*(u*a))^2 ≤ (v*a^2+t^2*w)^2 := by nlinarith only [ht,hs]
  have hg : 0 ≤ v*a^2 + t^2*w := by positivity
  exact (le_abs_self _).trans ((sq_le_sq.mp hj).trans_eq (abs_of_nonneg hg))

#print axioms paired_clm
#print axioms paired_kernel
#print axioms paired_young
end ADM.MovingGauge
