import ConeInjectCurrent

/-! # The compact-data limit of the regularized diagonal charge

At h = 0 the averaging operator is exactly the identity. For a fixed
classical solution all sufficiently wide windows therefore reduce to
one fixed interval with a continuous integrand in the scale and space.
-/
noncomputable section
namespace ADM.Cone.KG.Observe.Smooth
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff InnerProductSpace
set_option maxHeartbeats 900000
variable {κ v h : ℝ} {U : ℝ × ℝ → ℝ} {f g : Field}

def diagonal (s : ℝ) (f : Field) (h x : ℝ) :=
  row h (S h f) (S h f) (S h (dt f)) (S h (dt f)) (s,x)

theorem diagonal_cont (s : ℝ) (hf : ContDiff ℝ 2 f) :
    Continuous (Function.uncurry (diagonal s f)) := by
  have hc (F : Field) (hF : Continuous F) :
      Continuous (fun p : ℝ × ℝ => S p.1 F (s,p.2)) :=
    (avg_cont W_cont hF).comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have ha := hc f hf.continuous
  have hb := hc (dt f) (dt_smooth hf).continuous
  have he : Continuous (fun p : ℝ × ℝ => cut p.1 p.2) := by unfold cut; fun_prop
  exact (Complex.continuous_ofReal.comp he).mul
    ((ha.star.mul hb).sub (hb.star.mul ha))

theorem diagonal_zero (s : ℝ) (f : Field) (x : ℝ) :
    diagonal s f 0 x = density f f (s,x) := by
  simp [diagonal, row, wedge, cut, S_zero, density]

private theorem diagonal_support (s : ℝ) (hf : Supported f) :
    ∃ R : ℝ, 0 < R ∧ ∀ h ∈ Icc (0:ℝ) 1, ∀ A : ℝ, R ≤ A →
      Function.support (diagonal s f h) ⊆ Ioc (-A) A := by
  obtain ⟨B,hB⟩ := hf |s|
  refine ⟨|B|+2, by positivity, fun h hh A ha x hx => ?_⟩
  have hxa : |x| < A := by
    by_contra! hxa
    have hz : S h f (s,x) = 0 := by
      have he : EqOn (fun r : ℝ => (W r:ℂ)*f (s,x+h*r)) (fun _ => 0) (uIcc 0 1) := by
        intro r hr
        rw [uIcc_of_le zero_le_one] at hr
        have hm : |h*r| ≤ 1 := by
          rw [abs_mul,abs_of_nonneg hh.1,abs_of_nonneg hr.1]
          exact mul_le_one₀ hh.2 hr.1 hr.2
        have hb : B < |x+h*r| := by
          linarith only [le_abs_self B, hm, ha, hxa,
            show |x| ≤ |x+h*r| + |h*r| from by
              simpa only [add_sub_cancel_right] using abs_sub (x+h*r) (h*r)]
        dsimp only
        rw [hB s (x+h*r) le_rfl hb, mul_zero]
      unfold S avg
      dsimp only
      rw [intervalIntegral.integral_congr he]
      simp
    exact hx (by simp [diagonal,row,wedge,hz])
  exact ⟨(abs_lt.mp hxa).1,(abs_lt.mp hxa).2.le⟩

theorem Q_limit (s : ℝ) (hf : Solves v U f) :
    Tendsto (fun h => Q h f f s) (𝓝[>] (0:ℝ)) (𝓝 (charge f f s)) := by
  obtain ⟨R,hr,hs⟩ := diagonal_support s hf.support
  let J := fun h => ∫ x in -R..R, diagonal s f h x
  have hj : Continuous J :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (diagonal_cont s hf.smooth) continuous_const
  have hz : J 0 = charge f f s := by
    unfold J
    rw [intervalIntegral.integral_eq_integral_of_support_subset
      (hs 0 ⟨le_rfl,zero_le_one⟩ R le_rfl)]
    simp only [diagonal_zero,charge]
  rw [← hz]
  apply (hj.continuousWithinAt (x := (0:ℝ)) (s := Ioi 0)).tendsto.congr'
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, Ioc_mem_nhdsGT (inv_pos.mpr hr)] with h hh hh'
  have hb : R ≤ h⁻¹ := (le_inv_comm₀ hr hh.1).mpr hh'.2
  have h₀ := Ioc_subset_Icc_self hh
  change (∫ x in -R..R, diagonal s f h x) = ∫ x in -h⁻¹..h⁻¹, diagonal s f h x
  rw [intervalIntegral.integral_eq_integral_of_support_subset (hs h h₀ R le_rfl),
    intervalIntegral.integral_eq_integral_of_support_subset (hs h h₀ h⁻¹ hb)]

theorem Q_data_limit (s : ℝ) (f : State v U κ) :
    Tendsto (fun h => Q h f.1 f.1 s) (𝓝[>] (0:ℝ))
      (𝓝 (2 * Complex.I * (κ:ℂ) * (‖position 0 f‖^2:ℂ))) := by
  have e := Q_limit s f.2.1
  rw [conserved f.2.1 f.2.1 s 0, charge] at e
  simp_rw [density_zero f.2.2 f.2.2] at e
  rw [integral_const_mul, self_integral (fun x => f.1 (0,x)), ← position_norm_sq,
    Complex.ofReal_pow] at e
  exact e

#print axioms Q_limit
#print axioms Q_data_limit
end ADM.Cone.KG.Observe.Smooth
