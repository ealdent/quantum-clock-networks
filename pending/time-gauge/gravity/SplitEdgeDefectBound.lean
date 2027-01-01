import SplitEdgeDefectBase
import LatticeShearBase

/-! # Estimates controlled by the lapse derivative and the neighbor increments -/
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

variable {M : ℝ} {f : R}

theorem increment_nonneg (a : Cell n → ℝ) : 0 ≤ increment a := by
  rw [increment, mean_eq]
  exact mul_nonneg (inv_nonneg.mpr (count_pos n).le) (sum_nonneg fun _ _ => sq_nonneg _)

theorem cost_le (a : Cell n → ℝ) (hf : ∀ x, |forward n (sample n f) x| ≤ M) :
    |MixTest.cost (-D0 n) a f| ≤ M * increment a := by
  rw [cost_eq, abs_neg, increment, mean_eq, mean_eq, abs_mul,
    abs_of_pos (inv_pos.mpr (count_pos n)), mul_left_comm M, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_)
    (inv_nonneg.mpr (count_pos n).le)
  refine sum_le_sum fun x _ => ?_
  rw [Pi.mul_apply, Pi.pow_apply, abs_mul, abs_of_nonneg (sq_nonneg ((T n a - a) x))]
  exact mul_le_mul_of_nonneg_right (hf x) (sq_nonneg _)

theorem cost_energy_le (a : Cell n → ℝ) (hf : ∀ x, |forward n (sample n f) x| ≤ M) :
    |MixTest.cost (-D0 n) a f| ≤ M * mesh n ^ 2 * energy a := by
  rw [mul_assoc, ← increment_eq]
  exact cost_le a hf

theorem cost_lower (a : Cell n → ℝ)
    (hf : ∀ x, T n a x ≠ a x → M ≤ forward n (sample n f) x) :
    M * increment a ≤ -MixTest.cost (-D0 n) a f := by
  rw [cost_eq, neg_neg, increment, mean_eq, mean_eq, mul_left_comm M, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (inv_nonneg.mpr (count_pos n).le)
  rw [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
  by_cases h : T n a x = a x
  · simp [h]
  exact mul_le_mul_of_nonneg_right (hf x h) (sq_nonneg _)

/-- A smooth lapse controls every forward difference, including edges crossing the cut. -/
theorem forward_le (hf : ∀ x, |eval x (chart.d 0 f)| ≤ M) (n : ℕ) (x : Cell n) :
    |forward n (sample n f) x| ≤ M := by
  let y := node n x
  obtain ⟨u, _, he⟩ := exists_hasDerivAt_eq_slope
    (fun s => eval (y + s • axis 0) f)
    (fun s => eval (y + s • axis 0) (chart.d 0 f))
    (mesh_pos n)
    (fun s _ => (hasDerivAt_axis 0 f y s).continuousAt.continuousWithinAt)
    (fun s _ => hasDerivAt_axis 0 f y s)
  have h := hf (y + u • axis 0)
  rw [he] at h
  rw [forward, ← sample_edge]
  change |eval y (edgeDelta n 0 false f)| ≤ M
  simp only [edgeDelta, edgeVec, Bool.false_eq_true, if_false, map_smul, map_sub, eval_translate,
    smul_eq_mul, zero_smul, add_zero, sub_zero, div_eq_mul_inv] at h ⊢
  rw [mul_comm]
  exact h

theorem forward_bound (f : R) : ∃ M : ℝ, 0 < M ∧ ∀ n (x : Cell n),
    |forward n (sample n f) x| ≤ M := by
  obtain ⟨b,hb⟩ := Quantum.LatticeShear.fixed_bound (chart.d 0 f)
  exact ⟨max b 1, one_pos.trans_le (le_max_right _ _),
    forward_le (fun x => (hb x).trans (le_max_left _ _))⟩

theorem fixed_bound (f : R) : ∃ M : ℝ, 0 < M ∧ ∀ n (a : Cell n → ℝ),
    |MixTest.cost (-D0 n) a f| ≤ M * increment a := by
  obtain ⟨M,hM,hf⟩ := forward_bound f
  exact ⟨M,hM,fun n a => cost_le a (hf n)⟩

#print axioms increment_nonneg
#print axioms cost_le
#print axioms cost_energy_le
#print axioms cost_lower
#print axioms forward_le
#print axioms forward_bound
#print axioms fixed_bound

end ADM.Split.EdgeDefect
