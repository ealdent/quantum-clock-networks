import SliceConeRegular
import SliceConeDerivative

/-! # Analyticity of the three desingularized tilt coefficients -/
noncomputable section
namespace ADM.Slice.Cone
open Pair Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1200000

variable {ι : Type} {r a b : ι → ℝ} {i : ι} {A B M t : ℝ}

private theorem analytic_den (M t : ℝ) : AnalyticAt ℝ (shiftDen M) t :=
  (analyticAt_id.pow 2).add (analyticAt_const.mul (analyticAt_const.sub (analyticAt_id.pow 2)))

theorem analytic_core (ha : A ≤ M) (hb : B < A) (ht : t ∈ Icc (0:ℝ) 1) :
    AnalyticAt ℝ (core M A B) t := by
  have hd : AnalyticAt ℝ (fun s => rad M A B s) t := by
    by_cases he : A = M
    · simpa only [rad,he,if_true,one_mul] using analytic_den (M - B) t
    · simpa only [rad,he,if_false] using (analytic_den (M-A) t).mul (analytic_den (M-B) t)
  have hr : AnalyticAt ℝ (fun s => Real.exp (Real.log (rad M A B s) * (1/2))) t :=
    ((hd.log (rad_pos ha hb ht)).mul analyticAt_const).rexp
  apply hr.congr
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds (rad_pos ha hb ht))] with s hs
  rw [core,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hs]

private theorem analytic_left (M A t : ℝ) : AnalyticAt ℝ (fun s => left M A s) t := by
  by_cases he : A = M
  · simpa [left,he] using (analyticAt_id (𝕜 := ℝ) (z := t))
  · simpa [left,he] using (analyticAt_const (𝕜 := ℝ) (x := t) (v := (1 : ℝ)))

private theorem analytic_right (M A t : ℝ) : AnalyticAt ℝ (fun s => right M A s) t := by
  by_cases he : A = M
  · simpa [right,he] using (analyticAt_const (𝕜 := ℝ) (x := t) (v := (1 : ℝ)))
  · simpa [right,he] using (analyticAt_id (𝕜 := ℝ) (z := t))

theorem analyticU (r : ι → ℝ) (ha : a i ≤ M) (hb : b i < a i)
    (ht : t ∈ Icc (0:ℝ) 1) :
    AnalyticAt ℝ (fun s => speedU r a b M s i) t :=
  ((analyticAt_const (v := r i)).mul (analytic_left M (a i) t)).mul (analytic_core ha hb ht)

theorem analyticV (r : ι → ℝ) (ha : a i ≤ M) (hb : b i < a i)
    (ht : t ∈ Icc (0:ℝ) 1) :
    AnalyticAt ℝ (fun s => speedV r a b M s i) t :=
  ((analyticAt_const (v := r i * (a i - b i)^2)).mul
    ((analytic_right M (a i) t).pow 3)).div ((analytic_core ha hb ht).pow 3)
      (pow_ne_zero _ (core_pos ha hb ht).ne')

/-- The one-outcome product identity also holds at removable zero factors
under Lean's convention for total division. -/
theorem speed_product (r a b : ι → ℝ) (M s : ℝ) (i : ι) :
    speedU r a b M s i * speedV r a b M s i = speedW r a b M s i := by
  rw [speedU,speedV,speedW]
  by_cases hc : core M (a i) (b i) s = 0
  · simp [hc]
  field_simp
  linear_combination (r i)^2 * (a i - b i)^2 * right M (a i) s ^ 2 * lr M (a i) s

theorem analyticW (r : ι → ℝ) (ha : a i ≤ M) (hb : b i < a i)
    (ht : t ∈ Icc (0:ℝ) 1) :
    AnalyticAt ℝ (fun s => speedW r a b M s i) t := by
  simp_rw [← speed_product]
  exact (analyticU r ha hb ht).mul (analyticV r ha hb ht)

#print axioms analytic_core
#print axioms analyticU
#print axioms analyticV
#print axioms speed_product
#print axioms analyticW
end ADM.Slice.Cone
