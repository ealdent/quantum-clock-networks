import GowdyVolumeACDomination

/-! # Absolute continuity of both limiting clock laws

The volume distribution at fixed log area is globally dominated by
Lebesgue measure divided by 2π. The crossing distribution at fixed
log volume has a uniform density bound on each bounded interval of
log area. Both estimates hold for every profile with the stated
modulus, without selecting a particular limiting subsequence. -/

noncomputable section
namespace ADM.Gowdy.VolumeAC
open Set MeasureTheory Filter VolumeSharp VolumeLimit
open scoped Topology ENNReal NNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {D : ℝ} {f : Plane → ℝ}

theorem volume_le (hf : Profile D f) (hD : 0 ≤ D) (t : ℝ) :
    (volume_dist hf hD t).μ ≤ ENNReal.ofReal (1/(2*Real.pi)) • volume := by
  letI := (volume_dist hf hD t).prob
  refine dominated (by positivity) ?_
  intro a b hab
  rw [(volume_dist hf hD t).window hab]
  have he := hf.control (t,b) (t,a)
  simp only [modulus,sub_self,abs_zero,zero_mul,zero_add,abs_of_nonneg (sub_nonneg.mpr hab)] at he
  exact ((le_abs_self _).trans he).trans_eq (by ring)

theorem volume_local (hf : Profile D f) (hD : 0 ≤ D) (t h : ℝ) :
    (volume_dist hf hD t).μ.restrict (Icc (-h) h) ≤
      ENNReal.ofReal (1/(2*Real.pi)) • volume.restrict (Icc (-h) h) := by
  rw [← Measure.restrict_smul]
  exact Measure.restrict_mono Subset.rfl (volume_le hf hD t)

theorem volume_ac (hf : Profile D f) (hD : 0 ≤ D) (t : ℝ) :
    (volume_dist hf hD t).μ ≪ volume :=
  Measure.absolutelyContinuous_of_le_smul (volume_le hf hD t)

theorem area_le (hf : Profile D f) (hD : 0 ≤ D) (c h : ℝ) :
    (area_dist hf c).μ.restrict (Icc (-h) h) ≤
      ENNReal.ofReal ((3/4 + ceiling D (2*h))/(2*Real.pi)) • volume := by
  letI := (area_dist hf c).prob
  letI := (area_dist hf c).diffuse
  have hp := ceiling_pos hD (2*h)
  refine restrict_dominated (by positivity) ?_
  intro a b ha hab hb
  rw [(area_dist hf c).window hab,sub_sub_sub_cancel_left]
  have he := hf.control (a,c) (b,c)
  have habs : |a-b| = b-a := by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hab)]
  simp only [modulus,sub_self,abs_zero,add_zero,habs] at he
  have ht : |a| + |b| ≤ 2*h := by
    rw [two_mul]
    exact add_le_add (abs_le.mpr ⟨ha,hab.trans hb⟩) (abs_le.mpr ⟨ha.trans hab,hb⟩)
  have hc : ceiling D (|a| + |b|) ≤ ceiling D (2*h) :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4))) (by positivity)
  refine ((le_abs_self _).trans he).trans ?_
  rw [div_mul_eq_mul_div,mul_comm (3/4 + ceiling D (2*h))]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hc) (sub_nonneg.mpr hab)) (by positivity)

theorem area_local (hf : Profile D f) (hD : 0 ≤ D) (c h : ℝ) :
    (area_dist hf c).μ.restrict (Icc (-h) h) ≤
      ENNReal.ofReal ((3/4 + ceiling D (2*h))/(2*Real.pi)) • volume.restrict (Icc (-h) h) := by
  have he := Measure.restrict_mono (Subset.rfl : Icc (-h) h ⊆ Icc (-h) h)
    (area_le hf hD c h)
  rwa [Measure.restrict_restrict_of_subset Subset.rfl,Measure.restrict_smul] at he

theorem area_ac (hf : Profile D f) (hD : 0 ≤ D) (c : ℝ) :
    (area_dist hf c).μ ≪ volume :=
  absolute_of_restrict fun n =>
    Measure.absolutelyContinuous_of_le_smul (area_le hf hD c n)

#print axioms volume_le
#print axioms volume_local
#print axioms volume_ac
#print axioms area_le
#print axioms area_local
#print axioms area_ac

end ADM.Gowdy.VolumeAC
