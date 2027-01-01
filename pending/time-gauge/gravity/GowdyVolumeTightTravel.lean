import GowdyVolumeTightBase
import GowdyVolumeTravelEstimate

/-! # Energy control after removing a neighborhood of zero momentum

Division by k is bounded away from the origin. Truncation at large
momentum is used only for the finite-band travel inequality and is
then removed for each individual packet. -/

noncomputable section
namespace ADM.Gowdy.VolumeTight
open Filter History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCurrent VolumeEscape
open VolumeSubtract (run scalar mass)
open ArealFourier (fourier)
open ArealWindow (event event_ae event_inner event_le event_idem)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x z : Kin E} {R a b l r t d M : ℝ}

omit [CompleteSpace E] in
theorem reciprocal (hd : 0 < d) (hx : ‖x‖ ≤ 1) :
    ‖x - cut d x‖ ≤ 1 ∧ ∃ z : Kin E, TimesK z (x - cut d x) ∧ ‖z‖ ≤ d⁻¹ := by
  let y := x - cut d x
  have hy : ‖y‖ ≤ 1 := by
    refine le_trans ?_ hx
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub x (cut d x),cut_ae d x] with k hs hc
    change ‖(x - cut d x) k‖ ≤ ‖x k‖
    rw [hs,Pi.sub_apply,hc]
    by_cases hk : k ∈ Icc (-d) d
    · rw [indicator_of_mem hk,sub_self,norm_zero]
      exact norm_nonneg _
    rw [indicator_of_notMem hk,sub_zero]
  have he : ∀ᵐ k : ℝ, |k| ≤ d → y k = 0 := by
    filter_upwards [Lp.coeFn_sub x (cut d x),cut_ae d x] with k hs hc hk
    change (x - cut d x) k = 0
    rw [hs,Pi.sub_apply,hc,indicator_of_mem (show k ∈ Icc (-d) d from abs_le.mp hk),sub_self]
  let g := fun k : ℝ => (k:ℂ)⁻¹ • y k
  have hgb : ∀ᵐ k : ℝ, ‖g k‖ ≤ d⁻¹*‖y k‖ := by
    filter_upwards [he] with k hk
    change ‖(k:ℂ)⁻¹ • y k‖ ≤ _
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs]
    rcases le_total d |k| with h|h
    · exact mul_le_mul_of_nonneg_right (inv_anti₀ hd h) (norm_nonneg _)
    rw [hk h,norm_zero,mul_zero,mul_zero]
  have hg : MemLp g 2 (volume : Measure ℝ) := by
    have hm : Measurable (fun k : ℝ => (k:ℂ)⁻¹) := Complex.continuous_ofReal.measurable.inv
    exact (Lp.memLp y).of_le_mul (c := d⁻¹)
      (hm.aestronglyMeasurable.smul (Lp.memLp y).1) hgb
  refine ⟨hy,hg.toLp g,?_,?_⟩
  · filter_upwards [hg.coeFn_toLp,he] with k hk hh
    rw [hk]
    change (k:ℂ) • ((k:ℂ)⁻¹ • y k) = y k
    by_cases h : k = 0
    · rw [hh (by simpa [h] using hd.le),smul_zero,smul_zero]
    rw [smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr h)]
  · have hl : ‖hg.toLp g‖ ≤ ‖(d⁻¹:ℝ) • y‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hg.coeFn_toLp,hgb,Lp.coeFn_smul (d⁻¹:ℝ) y] with k hk hm hs
      rw [hk,hs,Pi.smul_apply,norm_smul (d⁻¹ : ℝ),Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]
      exact hm
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)] at hl
    exact hl.trans (mul_le_of_le_one_right (inv_pos.mpr hd).le hy)

theorem scalar_energy (z : Kin E) (t : ℝ) :
    VolumeTravel.energy (scalar E) z t = ‖z‖^2 := by
  have he (y : Kin E) : Lift ((scalar E).C t) y = y := by
    apply Lp.ext
    filter_upwards [lift_ae ((scalar E).C t) y] with k hk
    exact hk
  rw [VolumeTravel.energy,he]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).trans (by rw [LinearIsometryEquiv.norm_map])

def budget (d : ℝ) : ℝ := 3/4 + (d⁻¹)^2

theorem budget_pos (d : ℝ) : 0 < budget d := by unfold budget; positivity

theorem scalar_travel (hab : a ≤ b) (hlr : l < r) (hx : ‖x‖ ≤ 1)
    (hz : TimesK z x) (hn : ‖z‖ ≤ d⁻¹) :
    below (scalar E) x a l ≤ below (scalar E) x b r + (b-a)*budget d/(r-l) := by
  have h₁ := (below_continuous (scalar E) a l).continuousAt.tendsto.comp (cut_tendsto x)
  have h₂ := (below_continuous (scalar E) b r).continuousAt.tendsto.comp (cut_tendsto x)
  refine le_of_tendsto_of_tendsto h₁ (h₂.add tendsto_const_nhds) ?_
  refine Eventually.of_forall (fun R => ?_)
  have he (t : ℝ) (_ : t ∈ Icc a b) :
      VolumeTravel.energy (scalar E) (cut R z) t ≤ (d⁻¹)^2 := by
    rw [scalar_energy]
    exact pow_le_pow_left₀ (norm_nonneg _) ((cut_le R z).trans hn) 2
  have hm : ‖cut R x‖^2 ≤ 1 :=
    (pow_le_pow_left₀ (norm_nonneg _) ((cut_le R x).trans hx) 2).trans_eq (one_pow _)
  refine (VolumeTravel.past (scalar E) hab hlr (cut_times R hz)
    (cut_band R x) (cut_band R z) he).trans ?_
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_right (by norm_num) hm) le_rfl)
      (sub_nonneg.mpr hab)) (sub_nonneg.mpr hlr.le))

theorem travel (hab : a ≤ b) (hlr : l < r) (hd : 0 < d) (hx : ‖x‖ ≤ 1) :
    below (scalar E) x a l ≤ below (scalar E) x b r +
      4 * ‖cut d x‖ + (b-a)*budget d/(r-l) := by
  obtain ⟨hy,z,hz,hn⟩ := reciprocal hd hx
  have h₁ := (abs_le.mp (below_difference (scalar E) hx hy a l)).2
  have h₂ := (abs_le.mp (below_difference (scalar E) hx hy b r)).1
  rw [sub_sub_cancel] at h₁ h₂
  linarith only [h₁,h₂,scalar_travel hab hlr hy hz hn]

#print axioms reciprocal
#print axioms scalar_energy
#print axioms budget
#print axioms budget_pos
#print axioms scalar_travel
#print axioms travel

end ADM.Gowdy.VolumeTight
