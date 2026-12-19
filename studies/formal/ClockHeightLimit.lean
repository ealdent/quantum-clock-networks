import Formal.ClockHeightMoments

/-!
The normalized trial cost is asymptotic to four divided by
n squared times log n. No optimization of the constant is needed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle

open Filter Topology
def ratio (n : ℕ) := normFactor n / (Circle.multiplicity n * height (n-1)^2)

theorem more {n : ℕ} (h : 2 < n) : (n:ℝ) ≤ Circle.multiplicity n := by
  have p : 3 ≤ (n:ℝ) := by exact_mod_cast (show 3 ≤ n from h)
  rw [Circle.multiplicity]
  nlinarith [choose_two n]

theorem bounds {n : ℕ} (h : 2 < n) :
    1 - 1/Circle.multiplicity n - 1/height (n-1) ≤ ratio n ∧ ratio n ≤ 1 := by
  have p : 0 < n-1 := by omega
  have v := height_pos p
  have u := multiplicity_pos n
  have z : (n:ℝ) ≤ Circle.multiplicity n := more h
  have a := one_le p
  have b : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  rw [ratio,normFactor,square_formula p,triangles_eq,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    field_simp
    nlinarith
  rw [div_le_one (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr (b.trans z)) (sub_nonneg.mpr a)]

theorem tall : Tendsto (fun n : ℕ => height (n-1)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 2] with n p using (log_bounds p).1

theorem wide : Tendsto Circle.multiplicity atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 2] with n p using more p

theorem ratio_limit : Tendsto ratio atTop (𝓝 1) := by
  have k := ((tendsto_const_nhds (x:=(1:ℝ))).sub (wide.const_div_atTop 1)).sub
    (tall.const_div_atTop 1)
  rw [sub_zero,sub_zero] at k
  exact k.squeeze' tendsto_const_nhds
    ((eventually_gt_atTop 2).mono fun _ h => (bounds h).1)
    ((eventually_gt_atTop 2).mono fun _ h => (bounds h).2)

theorem payment_limit :
    Tendsto (fun n => scale n * expenseRatio n) atTop (𝓝 2) := by
  have d := ((tendsto_const_nhds (x:=(2:ℝ))).sub (tall.const_div_atTop 1)).div ratio_limit
    (by norm_num)
  rw [sub_zero,div_one] at d
  refine d.congr' ?_
  filter_upwards [eventually_gt_atTop 2] with n h
  have b := height_pos (show 0 < n-1 by omega)
  have g := multiplicity_pos n
  have p := norm_pos h
  simp only [Pi.div_apply,scale,expenseRatio,chargeFactor,ratio]
  field_simp

theorem upper_limit :
    Tendsto (fun n => orderScale n * expenseRatio n) atTop (𝓝 4) := by
  have d := payment_limit.div scale_limit (by norm_num)
  rw [show (2:ℝ)/(1/2) = 4 by norm_num] at d
  refine d.congr' ?_
  filter_upwards [eventually_gt_atTop 2] with n h
  have k := zero_lt_one.trans_le (scale_ge h)
  simp only [Pi.div_apply,div_div_eq_mul_div]
  field_simp

end ClockNetwork.Layer
