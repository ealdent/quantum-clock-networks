import SplitEdgeDefectBound

/-! # Vanishing mixed brackets for rough data and the leading smooth error -/
noncomputable section
namespace ADM.Split.EdgeDefect
open SplitLimit TorusSpace Filter Finset
open SplitADM Repeat
open KernelMove (D0)
open Transport (Stencil)
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ}

variable {a : (n : ℕ) → Cell n → ℝ}

theorem cost_limit_weighted {F : ℕ → R} {M : ℕ → ℝ}
    (hf : ∀ᶠ n in atTop, ∀ x, |forward n (sample n (F n)) x| ≤ M n)
    (ha : Tendsto (fun n => M n * increment (a n)) atTop (𝓝 0)) :
    Tendsto (fun n => MixTest.cost (-D0 n) (a n) (F n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ha
  filter_upwards [hf] with n hn
  rw [Real.norm_eq_abs]
  exact cost_le (a n) hn

theorem cost_limit (ha : Tendsto (fun n => increment (a n)) atTop (𝓝 0)) (f : R) :
    Tendsto (fun n => MixTest.cost (-D0 n) (a n) f) atTop (𝓝 0) := by
  obtain ⟨M,_,hf⟩ := forward_bound f
  apply cost_limit_weighted (M := fun _ => M) (Eventually.of_forall hf)
  simpa only [mul_zero] using ha.const_mul M

theorem increment_limit {B : ℝ} (ha : ∀ᶠ n in atTop, energy (a n) ≤ B) :
    Tendsto (fun n => increment (a n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => mesh n ^ 2 * B) atTop (𝓝 0) := by
    simpa using (mesh_zero.pow 2).mul_const B
  refine squeeze_zero' (Eventually.of_forall fun n => increment_nonneg (a n)) ?_ h
  filter_upwards [ha] with n hn
  rw [increment_eq]
  exact mul_le_mul_of_nonneg_left hn (sq_nonneg _)

theorem cost_limit_of_energy {B : ℝ} (ha : ∀ᶠ n in atTop, energy (a n) ≤ B) (f : R) :
    Tendsto (fun n => MixTest.cost (-D0 n) (a n) f) atTop (𝓝 0) :=
  cost_limit (increment_limit ha) f

theorem bracket_limit (ha : Tendsto (fun n => increment (a n)) atTop (𝓝 0)) (f : R) :
    Tendsto (fun n => poisson (Transport.generator (D0 n)) ((normal f).grid n)
      (AxialData.data 1 (a n) 0 1)) atTop (𝓝 0) ∧
    Tendsto (fun n => poisson (Transport.generator (D0 n)) ((Laplace.normalEdge f).grid n)
      (AxialData.data 1 (a n) 0 1)) atTop (𝓝 0) := by
  simp only [MixTest.centered (MixTest.point_dual _), MixTest.edge (MixTest.point_dual _), and_self]
  exact cost_limit ha f

/-- For two fixed smooth fields, the coefficient of the mesh squared has an exact limit. -/
theorem smooth_leading (u f : R) :
    Tendsto (fun n => MixTest.cost (-D0 n) (sample n u) f / mesh n ^ 2)
      atTop (𝓝 (-avg (chart.d 0 f * (chart.d 0 u)^2))) := by
  have h (v : R) : Joint (fun n => edgeDelta n 0 false v) (chart.d 0 v) :=
    ((Jets.const v).edge 0 false).base
  rw [sq (chart.d 0 u)]
  apply (((h f).mul ((h u).mul (h u))).mean_limit.neg).congr'
  refine Eventually.of_forall fun n => ?_
  have hs (v w : R) : sample n (v*w) = sample n v * sample n w := map_mul (gridCoeff n) v w
  simp only [hs, sample_edge, cost_eq, square_eq, mul_smul_comm, map_smul, smul_eq_mul, forward]
  rw [sq (gridEdge n 0 false (sample n u))]
  have hm := (mesh_pos n).ne'
  field_simp

#print axioms cost_limit_weighted
#print axioms cost_limit
#print axioms increment_limit
#print axioms cost_limit_of_energy
#print axioms bracket_limit
#print axioms smooth_leading

end ADM.Split.EdgeDefect
