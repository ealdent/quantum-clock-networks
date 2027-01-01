import SplitChainBase

/-! The first normal response measures the failure of the square rule. -/
noncomputable section
namespace ADM.Split.Chain
open SplitLimit TorusSpace Finset SplitADM Repeat
open AxialData (general data transverse solve)
open Transport (Stencil drift)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {n : ℕ} {B : Stencil n}

private theorem normal_site (hB : B 1 = 0) (a : Cell n → ℝ) (f : R) (t : ℝ)
    (x : Cell n) :
    read (line (data 1 a 0 1) (drift B (data 1 a 0 1)) t) x (normal f) =
      t * (2 * (sample n f * ((2 : ℝ) • (a * B a) - B (a * a))) x) +
      t^2 * (2 * (sample n f * (B a * B a)) x) := by
  rw [data_line hB, AxialData.normal_value]
  simp only [sample, transverse, solve, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  ring

/-- Exact finite response, including the second-order term in the momentum direction. -/
theorem normal_line (hB : B 1 = 0) (a : Cell n → ℝ) (f : R) (t : ℝ) :
    (normal f).grid n (line (data 1 a 0 1) (drift B (data 1 a 0 1)) t) =
      t * (2 * mean n (sample n f * ((2 : ℝ) • (a * B a) - B (a * a)))) +
      t^2 * (2 * mean n (sample n f * (B a * B a))) := by
  change mean n (fun x => read (line (data 1 a 0 1) (drift B (data 1 a 0 1)) t)
    x (normal f)) = _
  simp only [normal_site hB, mean_eq, sum_add_distrib, ← Finset.mul_sum]
  ring

theorem normalEdge_line (hB : B 1 = 0) (a : Cell n → ℝ) (f : R) (t : ℝ) :
    (Laplace.normalEdge f).grid n (line (data 1 a 0 1) (drift B (data 1 a 0 1)) t) =
      t * (2 * mean n (sample n f * ((2 : ℝ) • (a * B a) - B (a * a)))) +
      t^2 * (2 * mean n (sample n f * (B a * B a))) := by
  rw [← normal_line hB a f t, data_line hB]
  refine congrArg (mean n) (funext fun x => ?_)
  exact (AxialData.normalEdge_value _ _ _ _ _ f x).trans
    (AxialData.normal_value _ _ _ _ _ f x).symm

private theorem line_deriv (c b : ℝ) :
    HasDerivAt (fun t : ℝ => t * c + t^2 * b) c 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const c).add (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const b)

theorem normal_deriv (hB : B 1 = 0) (a : Cell n → ℝ) (f : R) :
    HasDerivAt (fun t => (normal f).grid n
      (line (data 1 a 0 1) (drift B (data 1 a 0 1)) t))
      (2 * mean n (sample n f * ((2 : ℝ) • (a * B a) - B (a * a)))) 0 := by
  simp only [normal_line hB]
  exact line_deriv _ _

theorem normalEdge_deriv (hB : B 1 = 0) (a : Cell n → ℝ) (f : R) :
    HasDerivAt (fun t => (Laplace.normalEdge f).grid n
      (line (data 1 a 0 1) (drift B (data 1 a 0 1)) t))
      (2 * mean n (sample n f * ((2 : ℝ) • (a * B a) - B (a * a)))) 0 := by
  simp only [normalEdge_line hB]
  exact line_deriv _ _

#print axioms normal_line
#print axioms normalEdge_line
#print axioms normal_deriv
#print axioms normalEdge_deriv

end ADM.Split.Chain
