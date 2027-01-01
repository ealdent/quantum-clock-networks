import ModularTime.AreaClockRoofAttain
import ModularTime.AreaFollowMetric

/-! Integrated gap for every finite common ensemble. The hypotheses on
the transfer are continuity, nonnegativity and a nonzero shear at zero,
and integrability of both costs on the positive axis. -/
noncomputable section
namespace ModularTime.Gowdy.ClockRoof
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1550000
variable {ι : Type*} {S : Finset ι} {t q : ι → ℝ} {a x k l d s r : ℝ}

theorem price_zero (hk : 0 < k) (hl : 0 < l) (ha : a ∈ Icc (0:ℝ) 1) (x : ℝ) :
    price k l 0 a x = 0 := by
  simp [price,radius,Real.sqrt_sq (line_pos hk hl ha).le]

theorem Mix.lower (m : Mix S t q a x) (hk : 0 < k) (hl : 0 < l) (hd : 0 ≤ d) :
    price k l d a x ≤ total S t q k l d := by
  rcases hd.eq_or_lt with he|hp
  · subst d
    rw [price_zero hk hl m.prob, total, Finset.sum_eq_zero]
    intro i hi
    rw [price_zero hk hl (m.points i hi),mul_zero]
  exact (m.estimate hk hl hp).1

def wt (s y : ℝ) := √(y^2+s)/2
def scaled (s r : ℝ) (D : ℝ → ℝ) (y : ℝ) := wt s y*wt r y*D y
def relaxed (s r : ℝ) (D : ℝ → ℝ) (a x y : ℝ) :=
  price (wt s y) (wt r y) (scaled s r D y) a x
def joint (s r : ℝ) (D : ℝ → ℝ) (S : Finset ι) (t q : ι → ℝ) (y : ℝ) :=
  total S t q (wt s y) (wt r y) (scaled s r D y)

theorem positive_weight (hs : 0 < s) (y : ℝ) : 0 < wt s y := by unfold wt;positivity

theorem integral_strict {D : ℝ → ℝ} (m : Mix S t q a x)
    (hx : 0 < x) (hm : x^2 < a*(1-a)) (hr : 0 < r) (hs : r < s)
    (hc : Continuous D) (hd : ∀ y, 0 ≤ D y) (h0 : 0 < D 0)
    (hi : IntegrableOn (joint s r D S t q) (Ioi 0))
    (hj : IntegrableOn (relaxed s r D a x) (Ioi 0)) :
    (∫ y in Ioi 0, relaxed s r D a x y) < ∫ y in Ioi 0, joint s r D S t q y := by
  let F := fun y => joint s r D S t q y-relaxed s r D a x y
  have hp := hr.trans hs
  have he (y : ℝ) : 0 ≤ F y := sub_nonneg.mpr (m.lower (positive_weight hp y)
    (positive_weight hr y) (mul_nonneg (mul_pos (positive_weight hp y)
      (positive_weight hr y)).le (hd y)))
  have hF : Continuous F := by
    unfold F joint total relaxed price radius line scaled wt
    fun_prop
  have hA : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < D y :=
    (hc.continuousWithinAt (s:=Ioi 0) (x:=0)).eventually (lt_mem_nhds h0)
  obtain ⟨z,hz,hz'⟩ := (hA.and (show ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y from self_mem_nhdsWithin)).exists
  obtain ⟨y,hy,hy',hyz⟩ := (hA.and
    ((show ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hz')))).exists
  have hu : 0 < F y+F z := by
    have hv := m.strict hx hm (positive_weight hp y) (positive_weight hr y)
      (positive_weight hp z) (positive_weight hr z)
      (mul_pos (mul_pos (positive_weight hp y) (positive_weight hr y)) hy)
      (mul_pos (mul_pos (positive_weight hp z) (positive_weight hr z)) hz)
      (weight_mismatch hs hy'.le hyz hr)
    unfold F joint relaxed scaled
    linarith only [hv]
  have ho : (Ioi 0 ∩ F ⁻¹' Ioi 0).Nonempty := by
    by_cases h : 0 < F y
    · exact ⟨y,hy',h⟩
    exact ⟨z,hz',show 0 < F z by linarith only [h,hu]⟩
  have hf : 0 < ∫ y in Ioi 0, F y := by
    apply (integral_pos_iff_support_of_nonneg (μ:=volume.restrict (Ioi 0)) he (hi.sub hj)).mpr
    rw [Measure.restrict_apply (measurableSet_support hF.measurable),inter_comm]
    exact lt_of_lt_of_le ((isOpen_Ioi.inter (isOpen_Ioi.preimage hF)).measure_pos volume ho)
      (measure_mono fun _ hz => ⟨hz.1,ne_of_gt hz.2⟩)
  unfold F at hf
  rwa [integral_sub hi hj,sub_pos] at hf

end ModularTime.Gowdy.ClockRoof
