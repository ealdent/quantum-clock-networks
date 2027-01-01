import SliceShift

/-! # One family of launch states for all continuous bounded readings -/
noncomputable section
namespace ADM.Slice.Shift
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 800000

def packet (n : ℕ) : H :=
  (exists_localized (show (0:ℝ) < 1 / ((n:ℝ)+1) by positivity)).choose

@[simp] theorem packet_norm (n : ℕ) : ‖packet n‖ = 1 :=
  (exists_localized (show (0:ℝ) < 1 / ((n:ℝ)+1) by positivity)).choose_spec.1

theorem packet_supported (n : ℕ) :
    Supported (Icc 0 (1 / ((n:ℝ)+1))) (packet n) :=
  (exists_localized (show (0:ℝ) < 1 / ((n:ℝ)+1) by positivity)).choose_spec.2

theorem U_supported {a b : ℝ} {ψ : H} (hψ : Supported (Icc a b) ψ) (t : ℝ) :
    Supported (Icc (a+t) (b+t)) (U t ψ) := by
  filter_upwards [U_ae t ψ, (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae hψ]
    with r hv hr hn
  rw [hv]
  apply hr
  rintro ⟨hl, hu⟩
  exact hn ⟨le_sub_iff_add_le.mp hl, sub_le_iff_le_add.mp hu⟩

variable (f : ℝ → ℝ) (hf : Continuous f) (hb : ∃ C : ℝ, ∀ r, |f r| ≤ C)

theorem packet_uniform {K : Set ℝ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ K,
      ‖view t f hf hb (packet n) - (f t : ℂ) • packet n‖ ≤ ε := by
  let V := {p : ℝ × ℝ | |f (p.1 + p.2) - f p.2| < ε}
  have ho : IsOpen V := isOpen_lt
    ((hf.comp (continuous_fst.add continuous_snd)).sub (hf.comp continuous_snd)).abs
    continuous_const
  have hc : ({0} : Set ℝ) ×ˢ K ⊆ V := by
    rintro ⟨r,t⟩ ⟨hr,_⟩
    change r = 0 at hr
    simpa [V, hr] using hε
  obtain ⟨A,B,hA,_,h0,hB,h⟩ := generalized_tube_lemma isCompact_singleton hK ho hc
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds (h0 (mem_singleton _)))
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)]
    with n hn t ht
  have he : ∀ r ∈ Icc 0 (1 / ((n:ℝ)+1)), |f (r+t) - f t| ≤ ε := by
    rintro r ⟨hl,hu⟩
    have hr : r ∈ A := hsub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hl]
      exact hu.trans_lt hn)
    exact le_of_lt (show |f (r+t) - f t| < ε from h (show (r,t) ∈ A ×ˢ B from ⟨hr,hB ht⟩))
  simpa only [packet_norm, mul_one] using view_error_on f hf hb (packet_supported n) he

theorem meter_uniform {K : Set ℝ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ K,
      ‖meter f hf hb (U t (packet n)) - (f t : ℂ) • U t (packet n)‖ ≤ ε := by
  filter_upwards [packet_uniform f hf hb hK hε] with n hn t ht
  have h := hn t ht
  rw [← (U t).norm_map, map_sub, map_smul] at h
  change ‖U t (U (-t) (meter f hf hb (U t (packet n)))) -
    (f t : ℂ) • U t (packet n)‖ ≤ ε at h
  rwa [← U_add, add_neg_cancel, U_zero] at h

#print axioms packet_uniform
#print axioms meter_uniform

end ADM.Slice.Shift
