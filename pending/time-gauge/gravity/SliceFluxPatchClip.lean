import SliceFluxPatchCut

/-! # Saturating the change in graph height, with a controlled derivative -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000

namespace Patch

def slope (s : ℝ) := Real.smoothTransition (2-s^2)
def sat (t : ℝ) := ∫ s in (0:ℝ)..t, slope s

theorem slope_smooth : ContDiff ℝ ∞ slope :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

theorem slope_bounds (s : ℝ) : slope s ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem sat_rate (s : ℝ) : HasDerivAt sat (slope s) s :=
  intervalIntegral.integral_hasDerivAt_right (slope_smooth.continuous.intervalIntegrable 0 s)
    (slope_smooth.continuous.stronglyMeasurableAtFilter _ _) slope_smooth.continuous.continuousAt

theorem sat_smooth : ContDiff ℝ ∞ sat := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun t => (sat_rate t).differentiableAt,
    (show deriv sat = slope from funext fun s => (sat_rate s).deriv).symm ▸ slope_smooth⟩

theorem sat_near {t : ℝ} (ht : |t| ≤ 1) : sat t = t := by
  have e : EqOn slope (fun _ => 1) (uIcc (0:ℝ) t) := by
    intro s hs
    have h := abs_le.mp ht
    have hz : |s| ≤ 1 := by
      rcases mem_uIcc.mp hs with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [abs_le] <;> constructor <;> linarith
    apply Real.smoothTransition.one_of_one_le
    nlinarith [sq_abs s,abs_nonneg s]
  unfold sat
  rw [intervalIntegral.integral_congr e,intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one]

theorem sat_bound (t : ℝ) : |sat t| ≤ 2 := by
  have small {s : ℝ} (hs : |s| ≤ 2) : |sat s| ≤ 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=slope) (a:=(0:ℝ)) (b:=s) (C:=1) (fun x _ => by
        rw [Real.norm_eq_abs,abs_of_nonneg (slope_bounds x).1]
        exact (slope_bounds x).2)
    rw [Real.norm_eq_abs,one_mul,sub_zero] at h
    exact h.trans hs
  have away (s : ℝ) (hs : |s| ≤ 2) (ha : ∀ u ∈ uIcc s t, 2 ≤ |u|) : |sat t| ≤ 2 := by
    have he : EqOn slope (fun _ => 0) (uIcc s t) := by
      intro v hv
      apply Real.smoothTransition.zero_of_nonpos
      nlinarith [ha v hv,sq_abs v]
    have h : sat t = sat s := by
      unfold sat
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (slope_smooth.continuous.intervalIntegrable 0 s)
        (slope_smooth.continuous.intervalIntegrable s t),intervalIntegral.integral_congr he]
      simp
    rw [h]
    exact small hs
  rcases le_or_gt |t| 2 with ht | ht
  · exact small ht
  rcases lt_or_ge t 0 with hl | hl
  · rw [abs_of_neg hl] at ht
    apply away (-2) (by norm_num)
    intro v hv
    rw [uIcc_of_ge (by linarith : t ≤ -2)] at hv
    linarith [hv.2,neg_le_abs v]
  rw [abs_of_nonneg hl] at ht
  apply away 2 (by norm_num)
  intro v hv
  rw [uIcc_of_le ht.le] at hv
  exact hv.1.trans (le_abs_self _)

def clip (ε c : ℝ) (T : R) : R :=
  ⟨fun y => ε * sat ((eval y T-c)/ε),
    contDiff_const.mul (sat_smooth.comp (((smooth T).sub contDiff_const).div_const _)),
    fun i y => congrArg (fun z => ε * sat ((z-c)/ε)) (TorusSpace.periodic T i y)⟩

theorem clip_rate {ε : ℝ} (hε : 0 < ε) (c : ℝ) (T : R) (i : Fin 3) (y : Point) :
    eval y (chart.d i (clip ε c T)) = slope ((eval y T-c)/ε) * eval y (chart.d i T) := by
  have along (f : R) : HasDerivAt (fun t : ℝ => eval (y+t • TorusSpace.axis i) f)
      (eval y (chart.d i f)) 0 := by
    simpa only [zero_smul,add_zero] using hasDerivAt_axis i f y 0
  have h := ((along T).sub_const c).div_const ε
  have hd := ((sat_rate _).comp (0:ℝ) h).const_mul ε
  have he := (along (clip ε c T)).unique hd
  simpa only [zero_smul,add_zero] using (he.trans (by field_simp : _ = slope ((eval (y+(0:ℝ) • TorusSpace.axis i) T-c)/ε) * eval y (chart.d i T)))

#print axioms sat_smooth
#print axioms sat_bound
#print axioms clip_rate
end Patch
end ADM.Slice.GraphFlux
