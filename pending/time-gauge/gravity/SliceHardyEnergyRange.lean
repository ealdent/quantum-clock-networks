import SliceHardyEnergyPackets
import SliceNumerical

/-! # The numerical range on the Hardy sector is exactly the open positive ray -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter MeasureTheory Gowdy.Weyl
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1000000

open Set
variable {a b e : ℝ} {x w : Space}

theorem fourier_mass (x : Space) :
    Integrable (fun r : ℝ => ‖fourier (embed x) r‖^2) volume ∧
    (∫ r : ℝ, ‖fourier (embed x) r‖^2) = ‖x‖^2 := by
  let z := fourier (embed x)
  have hi := L2.integrable_inner (𝕜 := ℂ) z z
  have he : (fun r : ℝ => ‖fourier (embed x) r‖^2) =
      fun r => RCLike.re ⟪z r,z r⟫_ℂ :=
    funext fun r => (inner_self_eq_norm_sq (𝕜 := ℂ) (z r)).symm
  rw [he]
  refine ⟨hi.re, ?_⟩
  rw [integral_re hi,← L2.inner_def,inner_self_eq_norm_sq]
  rw [show z = fourier (embed x) from rfl,LinearIsometryEquiv.norm_map,LinearIsometry.norm_map]

theorem band_bounds (hd : HasDerivAt (fun s => flow s x) w 0)
    (hp : Shift.Supported (Icc a b) (fourier (embed x))) :
    -(⟪x,w⟫_ℂ).im ∈ Icc (a * ‖x‖^2) (b * ‖x‖^2) := by
  obtain ⟨hi,he⟩ := energy_formula (velocity_embed hd)
  obtain ⟨hm,hmass⟩ := fourier_mass x
  rw [← embed.inner_map_map x w,he,← hmass,← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_mono_ae (hm.const_mul a) hi
    filter_upwards [hp] with r hr
    by_cases h : r ∈ Icc a b
    · exact mul_le_mul_of_nonneg_right h.1 (sq_nonneg _)
    rw [hr h]
    simp
  · apply integral_mono_ae hi (hm.const_mul b)
    filter_upwards [hp] with r hr
    by_cases h : r ∈ Icc a b
    · exact mul_le_mul_of_nonneg_right h.2 (sq_nonneg _)
    rw [hr h]
    simp

/-- A normalized differentiable vector in any compact positive band attains
an expectation in that band. -/
theorem band_attain (ha : 0 ≤ a) (hab : a < b) :
    ∃ e ∈ Icc a b, Attains flow 0 e := by
  obtain ⟨y,v,hy,hd,hp⟩ := band_packet ha hab
  obtain ⟨h₁,h₂⟩ := band_bounds hd hp
  have hn := sq_pos_of_ne_zero hy
  refine ⟨-(⟪y,v⟫_ℂ).im / ‖y‖^2,
    ⟨(le_div_iff₀ hn).mpr h₁,(div_le_iff₀ hn).mpr h₂⟩, Attains.scale hy hd ?_⟩
  rw [group.zero,ContinuousLinearMap.one_apply,div_mul_cancel₀ _ hn.ne']

/-- The numerical range is independent of the time of evaluation. -/
theorem attains_iff (t e : ℝ) : Attains flow t e ↔ 0 < e := by
  refine ⟨attain_pos,fun he => ?_⟩
  obtain ⟨l,hl,h₁⟩ := band_attain le_rfl he
  obtain ⟨r,hr,h₂⟩ := band_attain he.le (lt_add_one e)
  exact group.attains_translate (GroupLaw.attains_between h₁ h₂ hl.2 hr.1) t

theorem lower_iff (a : ℝ) : GroupLaw.Lower flow a ↔ a ≤ 0 := by
  rw [group.lower_iff]
  refine ⟨fun h => ?_,fun ha _ he => ha.trans (attain_pos he).le⟩
  by_contra! ha
  exact (half_lt_self ha).not_ge (h _ ((attains_iff 0 _).mpr (half_pos ha)))

#print axioms fourier_mass
#print axioms band_bounds
#print axioms band_attain
#print axioms attains_iff
#print axioms lower_iff
end ADM.Slice.Hardy
