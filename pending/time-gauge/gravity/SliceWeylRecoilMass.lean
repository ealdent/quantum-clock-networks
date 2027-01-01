import SliceWeylRecoilSpectral

/-! # A positive amount of the recoil signal must be away from the origin -/
noncomputable section
namespace ADM.Slice.Tidal.Recoil
open Filter MeasureTheory Set WaveSharp AddCircle
open scoped Real Topology ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000
variable {δ : ℝ}

/-- Euclidean norm on the circle here is shortest angular distance. -/
theorem angle_bound (x : ℝ) : ‖(x:CircleT)‖ / π ≤ |Real.sin (x/2)| := by
  have hb : ‖(x:CircleT)‖ ≤ |2*π| / 2 :=
    AddCircle.norm_le_half_period (2*π) (by positivity)
  rw [AddCircle.norm_eq] at hb ⊢
  generalize round ((2*π)⁻¹ * x) = n at hb ⊢
  rw [abs_of_pos (by positivity : (0:ℝ) < 2*π)] at hb
  have hs : |Real.sin (x/2)| = |Real.sin ((x-n*(2*π))/2)| := by
    rw [Real.abs_sin_half,Real.abs_sin_half,Real.cos_sub_int_mul_two_pi]
  rw [hs]
  have hg := Real.mul_abs_le_abs_sin (x := (x-n*(2*π))/2)
    (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hg
  exact le_trans (le_of_eq (by ring)) hg

theorem cap_pos : 0 < cap := zero_lt_one.trans_le cap_one

def radius : ℝ := 1 / (4 * cap)
def distance : ℝ := radius / π

theorem radius_pos : 0 < radius := one_div_pos.mpr (by linarith [cap_pos])
theorem radius_le : radius ≤ 1 := div_le_self zero_le_one (by linarith [cap_one])
theorem distance_pos : 0 < distance := div_pos radius_pos Real.pi_pos
theorem distance_lt : distance < radius :=
  div_lt_self radius_pos (by linarith [Real.two_le_pi])

private theorem young (t : ℝ) : t ≤ radius * t^2 + cap := by
  have h := cap_pos
  rw [radius]
  field_simp
  nlinarith [sq_nonneg (t - 2 * cap)]

/-- Quantitative positive superlevel mass under normalized Haar measure. -/
theorem high_mass (p : Smear.Profile δ) (hp : ∀ n, p.a n ≤ 1) :
    radius ≤ μ.real {z | 1 / 2 < (normalized p).probe z} := by
  let f := (normalized p).probe
  let S := {z | 1 / 2 < f z}
  have hf : Continuous f := (normalized p).probe_continuous
  have hs : MeasurableSet S := (isOpen_lt continuous_const hf).measurableSet
  have hi : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun z => f z ^ 2) μ :=
    (hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h3 : Integrable (S.indicator fun _ => cap) μ := (integrable_const cap).indicator hs
  have hc : Integrable (fun _ : CircleT => (1:ℝ)/2) μ := integrable_const _
  have h4 : Integrable (fun z : CircleT => (1:ℝ)/2 + radius * f z ^ 2) μ :=
    hc.add (h2.const_mul radius)
  have hu : (∫ z, f z ∂μ) ≤
      ∫ z, (1:ℝ)/2 + radius * f z ^ 2 + S.indicator (fun _ => cap) z ∂μ := by
    apply integral_mono hi (h4.add h3)
    intro z
    simp only [Pi.add_apply]
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      linarith [young (f z)]
    · rw [indicator_of_notMem hz,add_zero]
      exact (not_lt.mp hz).trans (le_add_of_nonneg_right (mul_nonneg radius_pos.le (sq_nonneg _)))
  have hm : (∫ z, f z ∂μ) = 1 := (normalized p).probe_mean
  rw [hm,integral_add h4 h3,integral_add hc (h2.const_mul _),
    integral_const,measureReal_univ_eq_one,one_smul,integral_const_mul,
    integral_indicator_const _ hs,smul_eq_mul] at hu
  have he : radius * (∫ z, f z ^ 2 ∂μ) ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_left (second_moment p hp) radius_pos.le).trans ?_
    have h := cap_pos
    rw [radius]
    field_simp
    exact le_rfl
  change 1 / (4 * cap) ≤ μ.real S
  rw [div_le_iff₀ (by linarith [cap_pos])]
  linarith

theorem positive_exterior (p : Smear.Profile δ) (hp : ∀ n, p.a n ≤ 1) :
    ∃ x : ℝ, distance < |Real.sin (x/2)| ∧ 1 / 2 < (normalized p).probe (x:CircleT) := by
  by_contra hn
  have hs : {z | 1 / 2 < (normalized p).probe z} ⊆ Metric.closedBall (0:CircleT) radius := by
    intro z hz
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! hx
    exact hn ⟨x,lt_of_lt_of_le ((div_lt_div_iff_of_pos_right Real.pi_pos).mpr hx)
      (angle_bound x),hz⟩
  exact distance_lt.not_ge ((high_mass p hp).trans
    ((measureReal_mono hs).trans (box_mass radius_pos radius_le).le))

#print axioms angle_bound
#print axioms high_mass
#print axioms positive_exterior

end ADM.Slice.Tidal.Recoil
