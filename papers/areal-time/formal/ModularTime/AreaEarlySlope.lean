import ModularTime.AreaEarlyWeight

/-! Positive global slope of the invariant cross moment in log area.
Its limit at small frequency-area product is 2/π. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1450000

def part (x y : ℝ) := kernel (2*x*y) * weight y
def rawSlope (x : ℝ) := (2/π)*(∫ y in Ioi (0:ℝ), part x y)

theorem part_pos (x y : ℝ) : 0 < part x y :=
  mul_pos ((exp_pos _).trans_le (kernel_lower _)) (weight_pos y)

theorem part_cont (x : ℝ) : Continuous (part x) :=
  (kernel_cont.comp (show Continuous (fun y => 2*x*y) by fun_prop)).mul weight_cont

theorem part_bound (x y : ℝ) : ‖part x y‖ ≤ weight y := by
  rw [norm_eq_abs,abs_of_pos (part_pos x y)]
  apply mul_le_of_le_one_left (weight_pos y).le
  calc
    _ ≤ ∫ s in Ioi (0:ℝ), exp (-s) := by
      apply integral_mono_ae (ray_int (2*x*y)) (integrableOn_exp_neg_Ioi 0)
      filter_upwards with s
      exact (le_abs_self _).trans ((norm_eq_abs _).ge.trans (ray_bound (2*x*y) s))
    _ = 1 := by rw [integral_exp_neg_Ioi,neg_zero,exp_zero]

theorem part_int (x : ℝ) : IntegrableOn (part x) (Ioi 0) :=
  weight_int.mono' (part_cont x).aestronglyMeasurable (Eventually.of_forall (part_bound x))

theorem slope_cont : Continuous rawSlope := by
  apply continuous_const.mul
  apply continuous_of_dominated (F:=part) _ _ weight_int
  · filter_upwards with y
    exact (kernel_cont.comp (show Continuous (fun x => 2*x*y) by fun_prop)).mul continuous_const
  · exact fun x => (part_cont x).aestronglyMeasurable
  exact fun x => Eventually.of_forall (part_bound x)

theorem slope_zero : rawSlope 0 = 2/π := by
  simp only [rawSlope,part,mul_zero,zero_mul,kernel_zero,one_mul,weight_mass,mul_one]

theorem slope_pos (x : ℝ) : 0 < rawSlope x := by
  apply mul_pos (by positivity)
  apply (integral_pos_iff_support_of_nonneg (fun y => (part_pos x y).le) (part_int x)).mpr
  have he : Function.support (part x) = univ :=
    eq_univ_of_forall (fun y => (part_pos x y).ne')
  rw [he,Measure.restrict_apply_univ,volume_Ioi]
  exact ENNReal.zero_lt_top

theorem slope_anti : AntitoneOn rawSlope (Ici 0) := by
  intro x hx z hz hxz
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono_ae (part_int z) (part_int x)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
  have hy' : 0 < y := hy
  have hx' : 0 ≤ x := hx
  have hz' : 0 ≤ z := hz
  exact mul_le_mul_of_nonneg_right (kernel_anti
    (show 2*x*y ∈ Ici (0:ℝ) by rw [mem_Ici];positivity)
    (show 2*z*y ∈ Ici (0:ℝ) by rw [mem_Ici];positivity)
    (by gcongr)) (weight_pos _).le

theorem slope_high {x : ℝ} (hx : 0 < x) : rawSlope x ≤ 4/(π*x) := by
  have hn := neg_neg_of_pos hx
  have hi := (integrableOn_exp_mul_Ioi hn 0).const_mul (2:ℝ)
  have h (y : ℝ) : part x y ≤ 2*exp (-x*y) := by
    apply le_trans (mul_le_of_le_one_right
      ((exp_pos _).trans_le (kernel_lower (2*x*y))).le (weight_le y))
    convert kernel_upper (2*x*y) using 3
    ring
  calc
    _ ≤ (2/π)*(∫ y in Ioi (0:ℝ), 2*exp (-x*y)) :=
      mul_le_mul_of_nonneg_left (integral_mono_ae (part_int x) hi
        (Eventually.of_forall h)) (by positivity)
    _ = _ := by
      rw [integral_const_mul,integral_exp_mul_Ioi hn,mul_zero,exp_zero]
      field_simp
      norm_num

end ModularTime.Gowdy.Early
