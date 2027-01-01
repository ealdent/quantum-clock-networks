import TorusMovingCurvLocal

/-! # Integrating first-jet estimates on the torus

The pointwise block norm is the maximum of finitely many entries. Its
square is controlled by the sum of squares of the tensor and its gradient.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving.Curv
open TorusSpace Wheeler Filter
open scoped Topology ContDiff
open TorusAtlas (Atlas Ball Gauge frame)
open EinsteinVertex (gradient raised)
open Taylor (point)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Finset
open TorusStaticCurv (gradSq grad_bound)
variable {s c : ℝ} {u : Atlas s c} {d z : Input}

theorem point_sq (Y : Tensor R) (x : Point) :
    ‖point x Y‖^2 ≤ eval x (pair Y Y) := by
  simp only [pair,map_sum,← sq]
  have h (i : I) := sum_nonneg (s:=univ) (fun j _ => sq_nonneg (eval x (Y i j)))
  apply (Real.le_sqrt (norm_nonneg _) (sum_nonneg fun i _ => h i)).mp
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
  rw [Real.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (single_le_sum (f:=fun k => eval x (Y i k)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans (single_le_sum (fun k _ => h k) (mem_univ i))

theorem step_sq (Y : Tensor R) (x : Point) :
    ‖step Y x‖^2 ≤ eval x (pair Y Y + gradSq Y) := by
  obtain ⟨a,ha,he,h⟩ := grad_bound x Y
  have hc : ‖(fun k => point x (dT chart k Y))‖ ≤ a := by
    refine (pi_norm_le_iff_of_nonneg ha).mpr fun k =>
      (pi_norm_le_iff_of_nonneg ha).mpr fun i =>
        (pi_norm_le_iff_of_nonneg ha).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    exact h k i j
  have hp := point_sq Y x
  have hn := (sq_nonneg _).trans hp
  rw [map_add,← he,step,Prod.norm_def]
  change (max ‖point x Y‖ ‖((fun k => point x (dT chart k Y)), (0 : ℝ × Vec ℝ))‖)^2 ≤ _
  rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  rcases le_total ‖point x Y‖ ‖(fun k => point x (dT chart k Y))‖ with h₁|h₁
  · rw [max_eq_right h₁]
    exact (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans (le_add_of_nonneg_left hn)
  · rw [max_eq_left h₁]
    exact hp.trans (le_add_of_nonneg_right (sq_nonneg _))

theorem avg_step {C : ℝ} {f : R} {Y : Tensor R} (hc : 0 ≤ C)
    (h : ∀ x, |eval x f| ≤ C * ‖step Y x‖^2) : |avg f| ≤ C * H1 Y ^ 2 := by
  have h₁ (x : Point) : |eval x f| ≤ eval x (C • (pair Y Y + gradSq Y)) := by
    rw [map_smul,smul_eq_mul]
    exact (h x).trans (mul_le_mul_of_nonneg_left (step_sq Y x) hc)
  refine le_trans (b:=avg (C • (pair Y Y + gradSq Y))) (abs_le.mpr ⟨?_,?_⟩) ?_
  · rw [← map_neg]
    exact LatticeGauge.compare fun x => by rw [map_neg]; exact (abs_le.mp (h₁ x)).1
  · exact LatticeGauge.compare fun x => (abs_le.mp (h₁ x)).2
  · rw [map_smul,smul_eq_mul,map_add,← M_sq,← TorusStaticCurv.energy,← G_sq,H1]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg (M_nonneg Y) (G_nonneg Y)]) hc

#print axioms point_sq
#print axioms step_sq
#print axioms avg_step
end ADM.Quantum.Motion.Moving.Curv
