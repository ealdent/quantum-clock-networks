import HJTensorNorm
import HJSampleEvents
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # What the quadratic statistic reads on ordinary field configurations

Any square-summable sequence has zero reading. Bessel's inequality
is proved in the normalized spatial pairing of the original ADM
field tests. It applies in particular to smooth perturbations.
-/
noncomputable section
namespace ADM.Quantum.HJ.Sample
open TorusSpace Wheeler Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 900000

theorem weighted_partial (v : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range N, ((i:ℝ)+1) * v i) =
      (N:ℝ) * (∑ i ∈ range N, v i) - ∑ i ∈ range N, ∑ j ∈ range i, v j := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ v, sum_range_succ (fun i => ∑ j ∈ range i, v j),
      Nat.cast_succ]
    ring

theorem square_limit {y : ℕ → ℝ} (hy : Summable (fun n => y n ^ 2)) :
    Tendsto (statistic y) atTop (𝓝 0) := by
  have h := hy.hasSum.tendsto_sum_nat
  have e := h.sub h.cesaro
  rw [sub_self] at e
  refine e.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hn : (N:ℝ) ≠ 0 := by positivity
  rw [statistic, weighted_partial (fun n => y n ^ 2)]
  field_simp

theorem pair_nonneg (w : Fields J) : 0 ≤ pairing w w := by
  rw [pairing_def]
  apply sum_nonneg
  intro i _
  by_cases h : w i = 0
  · simp [h]
  obtain ⟨x,hx⟩ : ∃ x, eval x (w i) ≠ 0 := by
    by_contra! e
    exact h (eval_ext (by intro y; rw [e,map_zero]))
  exact (avg_pos_of_point _ (fun y => by rw [map_mul]; exact mul_self_nonneg _) x
    (by rw [map_mul]; exact mul_self_pos.mpr hx)).le

theorem pair_symm (v w : Fields J) : pairing v w = pairing w v := by
  rw [pairing_def, pairing_def]
  exact sum_congr rfl (fun i _ => by rw [mul_comm])

theorem bessel (e : ℕ → Fields J) (h : ∀ i j, pairing (e i) (e j) = if i=j then 1 else 0)
    (w : Fields J) : Summable (fun n => (pairing (e n) w)^2) := by
  refine summable_of_sum_range_le (c := pairing w w) (fun _ => sq_nonneg _) fun N => ?_
  let p : Fields J := ∑ i ∈ range N, (pairing (e i) w) • e i
  have he (i : ℕ) (hi : i ∈ range N) : pairing (e i) p = pairing (e i) w := by
    simp [p, map_sum, map_smul, smul_eq_mul, h, hi]
  have hw : pairing p w = ∑ i ∈ range N, pairing (e i) w ^ 2 := by
    simp [p, map_sum, map_smul, LinearMap.sum_apply, pow_two]
  have hh : pairing p p = pairing p w := by
    conv_lhs => lhs; arg 1; unfold p
    rw [map_sum, hw]
    refine sum_congr rfl fun i hi => ?_
    rw [map_smul, smul_eq_mul, pair_symm p, he i hi, pow_two]
  have hp := pair_nonneg (w-p)
  rw [map_sub, map_sub pairing, LinearMap.sub_apply, LinearMap.sub_apply, pair_symm w p, hh, hw] at hp
  linarith

def coefficients (b d : ℝ) (w : Fields J) (n : ℕ) := pairing (polarizedMode (n+1) b d) w

theorem smooth_coefficients (b d : ℝ) (hu : b^2+d^2=1) (w : Fields J) :
    Summable (fun n => (coefficients b d w n)^2) := by
  apply bessel (fun n => polarizedMode (n+1) b d) _ w
  intro i j
  split
  · rename_i he
    subst j
    rw [polarizedMode_pairing (Nat.succ_pos i)]
    convert hu using 1
    ring
  · rename_i he
    exact polarizedMode_orthogonal (by omega) b d b d

#print axioms weighted_partial
#print axioms square_limit
#print axioms pair_nonneg
#print axioms bessel
#print axioms smooth_coefficients
end ADM.Quantum.HJ.Sample
