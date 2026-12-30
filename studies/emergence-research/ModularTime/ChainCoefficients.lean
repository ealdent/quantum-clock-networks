import ModularTime.ChainTone
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
namespace ModularTime.Harmonics
open Real Set MeasureTheory Filter Topology

theorem uniform {x : ℕ → ℝ} (a : Summable x) (t : ℝ) :
    Summable (fun i => x i * C i t) := by
  apply a.norm.of_norm_bounded
  intro i
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (Cbound _ _)

theorem series_cont {x : ℕ → ℝ} (a : Summable x) : Continuous (series x) := by
  exact continuous_tsum (f := fun i t => x i*C i t) (fun i => continuous_const.mul (ccont i)) a.norm
    (fun i t => by rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (Cbound _ _))

theorem coefficient {k : ℕ} (h : 0 < k) {x : ℕ → ℝ} (a : Summable x) :
    (∫ t in Ioc (0:ℝ) π, series x t * C k t) = x k * (π/2) := by
  let μ := volume.restrict (Ioc (0:ℝ) π)
  let F := fun i t => (x i*C i t) * C k t
  have b : ∀ i, AEStronglyMeasurable (F i) μ := fun i =>
     ((continuous_const.mul (ccont i)).mul (ccont k)).aestronglyMeasurable
  have p : ∀ i, ∀ᵐ t ∂μ, ‖F i t‖ ≤ ‖x i‖ := fun i => Eventually.of_forall fun t => by
    simp only [F,norm_mul]
    exact (mul_le_of_le_one_right (by positivity) (Cbound k t)).trans
      (mul_le_of_le_one_right (by positivity) (Cbound i t))
  have v : Integrable (fun _ : ℝ => ∑' i, ‖x i‖) μ := by
    exact (continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have q := hasSum_integral_of_dominated_convergence (μ := μ)
    (F := F) (f := fun t => series x t*C k t)
    (fun i _ => ‖x i‖) b p (Eventually.of_forall (fun _ => a.norm)) v
    (Eventually.of_forall (fun t => (uniform a t).hasSum.mul_right (C k t)))
  rw [← q.tsum_eq]
  have e : ∀ i, (∫ t, F i t ∂μ) = if i=k then x k*(π/2) else 0 := by
    intro i
    simp only [μ,F,mul_assoc,integral_const_mul,orthogonal h]
    split
    next z => rw [z]
    next => rw [mul_zero]
  simp_rw [e,tsum_ite_eq]

def int (f : ℝ → ℝ) := ∫ t in Ioc (0:ℝ) π, f t

theorem integrable {f : ℝ → ℝ} (c : Continuous f) :
    IntegrableOn f (Ioc (0:ℝ) π) := c.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem high_pair {k : ℕ} (h : 0 < k) (n : ℕ) {x : ℕ → ℝ} (a : Summable x) :
    int (fun t => S n t * series x t * S (k+n) t) = (x k - x (k+2*n))*(π/4) := by
  have w : (fun t => S n t * series x t * S (k+n) t) =
      fun t => (series x t*C k t-series x t*C (k+2*n) t)/2 := by
    funext t
    rw [mul_right_comm,sin_pair]
    ring
  rw [w,int,integral_div,integral_sub (integrable ((series_cont a).mul (ccont k)))
    (integrable ((series_cont a).mul (ccont (k+2*n)))),coefficient h a,
    coefficient (by omega : 0 < k+2*n) a]
  ring

end ModularTime.Harmonics

