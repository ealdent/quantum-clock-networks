import ADMSylvester
import Mathlib.Analysis.Matrix.Order

/-! # Positivity of the metric contraction after removing the trace

At each spatial point the metric has the form BᵀB. Acting on both
indices gives the squared sum of the entries of B P Bᵀ.
-/
noncomputable section
namespace ADM.Quantum.Chern
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 940000

open scoped Matrix

private theorem factor_both (B P : Tensor ℝ) :
    both (act (transpose B) B) P = both (transpose B) (both B P) := by
  simp only [both_act, transpose_act, act_assoc]

private theorem transfer (B P T : Tensor ℝ) :
    pair P (both (transpose B) T) = pair (both B P) T := by
  rw [both_act, pair_act, pair_act_right, transpose_transpose,
    both_act, act_assoc]

private theorem frobenius_pos {P : Tensor ℝ} (hp : P ≠ 0) : 0 < pair P P := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  change P i j ≠ 0 at hj
  exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
    ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
      ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩⟩

private theorem matrix_pos (q b : Matrix I I ℝ) (P : Tensor ℝ)
    (hq : q.PosDef) (hi : act b q = delta) (hp : P ≠ 0) :
    0 < pair P (both q P) := by
  obtain ⟨B,_,hB⟩ := Matrix.posDef_iff_eq_conjTranspose_mul_self.mp hq
  have h : (q : Tensor ℝ) = act (transpose B) B := by
    rw [hB]
    funext i j
    simp [Matrix.mul_apply, transpose, act]
  rw [h, factor_both, transfer]
  apply frobenius_pos
  intro hz
  have hu := both_cancel b q hi P
  rw [h, factor_both, hz, both_act (transpose B) 0, zero_act, act_zero, both_act,
    zero_act, act_zero] at hu
  exact hp hu.symm

theorem metric_norm_pos (z : Q) (P : Tensor R) (x : Point) (hx : atPoint P x ≠ 0) :
    0 < eval x (pair P (both (g z).q P)) := by
  have hi : act (atPoint (g z).b x) (atPoint (g z).q x) = delta := by
    funext i j
    have h := congrArg (eval x) (congrFun (congrFun (g z).inverse i) j)
    simpa [act, atPoint, delta, apply_ite] using h
  have h := matrix_pos _ _ (atPoint P x) (positive_definite z x) hi hx
  simpa only [atPoint, pair, both, Matrix.of_apply, map_mul, map_sum] using h

theorem metric_norm_nonneg (z : Q) (P : Tensor R) (x : Point) :
    0 ≤ eval x (pair P (both (g z).q P)) := by
  by_cases hx : atPoint P x = 0
  · have he (i j : I) : eval x (P i j) = 0 :=
      congrFun (congrFun (congrArg Matrix.of.symm hx) i) j
    simp [pair, he]
  · exact (metric_norm_pos z P x hx).le

#print axioms metric_norm_pos
#print axioms metric_norm_nonneg
end ADM.Quantum.Chern
