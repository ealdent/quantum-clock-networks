import ConeObservationGlobal
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Growth estimates forward and backward from the observed slice -/
noncomputable section
namespace ADM.Cone.KG.Observe
open MeasureTheory Set Filter
open scoped Interval Topology RealInnerProductSpace ContDiff
set_option maxHeartbeats 850000

variable {v : ℝ} {U : ℝ × ℝ → ℝ} {g : Field}

private theorem scalar_growth {E : ℝ → ℝ} (hd : Differentiable ℝ E)
    (h : ∀ t, |deriv E t| ≤ 3 * E t) (t : ℝ) :
    E 0 ≤ Real.exp (3*|t|) * E t := by
  let G (r s : ℝ) := Real.exp (r*s) * E s
  have d (r s : ℝ) : HasDerivAt (G r) (Real.exp (r*s) * (r * E s + deriv E s)) s := by
    convert (((hasDerivAt_id' s).const_mul r).exp.mul (hd s).hasDerivAt) using 1
    ring
  rcases le_total 0 t with ht | ht
  · have gm : Monotone (G 3) := by
      apply monotone_of_hasDerivAt_nonneg (d 3)
      intro s
      exact mul_nonneg (Real.exp_pos _).le (by linarith only [(abs_le.mp (h s)).1])
    simpa only [G, mul_zero, Real.exp_zero, one_mul, abs_of_nonneg ht] using gm ht
  · have gm : Antitone (G (-3)) := by
      apply antitone_of_hasDerivAt_nonpos (d (-3))
      intro s
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (by linarith only [(abs_le.mp (h s)).2])
    rw [abs_of_nonpos ht]
    simpa only [G, mul_zero, Real.exp_zero, one_mul, mul_neg, neg_mul] using gm ht

theorem energy_growth (hu : Regular U) (hg : Solves v U g) (t : ℝ) :
    energy v U g 0 ≤ Real.exp (3*|t|) * energy v U g t :=
  scalar_growth (fun s => (energy_deriv hu hg s).differentiableAt) (energy_bound hu hg) t

#print axioms energy_growth
end ADM.Cone.KG.Observe
