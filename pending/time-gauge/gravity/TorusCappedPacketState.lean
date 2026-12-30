import TorusCappedPacketTail
import TorusShearPacketLocalization

/-! # Normalization and stability of localization under small norm errors -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Capped
open Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {α : Labels} {R : Finset AllMode} {C h : ℝ}

def normalize (x : ↥neutral) : ↥neutral := (‖x‖ : ℂ)⁻¹ • x

theorem normalize_unit {x : ↥neutral} (hx : 0 < ‖x‖) : ‖normalize x‖ = 1 := by
  rw [normalize, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hx.le, inv_mul_cancel₀ hx.ne']

theorem normalize_distance {x y : ↥neutral} (hx : 0 < ‖x‖) (hy : ‖y‖ = 1) :
    ‖normalize x - y‖ ≤ 2 * ‖x - y‖ := by
  have hn : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have he : normalize x - x = (1 - (‖x‖ : ℂ)) • normalize x := by
    rw [sub_smul, one_smul, normalize, smul_inv_smul₀ hn]
  have hu : ‖normalize x - x‖ ≤ ‖x - y‖ := by
    rw [he, norm_smul, normalize_unit hx, mul_one, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    simpa only [hy] using abs_norm_sub_norm_le x y
  rw [two_mul]
  have ht := dist_triangle (normalize x) x y
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at ht
  exact ht.trans (add_le_add_right hu _)

theorem normalize_mem (ha : SquareSummable α) {μ : AllOcc}
    (hμ : (normalize (raw R C α ha h)).val μ ≠ 0) : μ ∈ window R ⌊C / h⌋₊ := by
  by_contra hn
  apply hμ
  change (‖raw R C α ha h‖ : ℂ)⁻¹ • (raw R C α ha h).val μ = 0
  rw [raw_entry, if_neg hn, smul_zero]

theorem localized_of_close {ψ φ : ℝ → ↥neutral} (hp : Localized α φ)
    (hu : ∀ h > 0, ‖ψ h‖ = 1)
    (hc : Tendsto (fun h => ‖ψ h - φ h‖) (𝓝[>] 0) (𝓝 0)) : Localized α ψ := by
  refine ⟨hu, ?_⟩
  intro U hU η hη
  filter_upwards [self_mem_nhdsWithin, hp.control U hU _ (half_pos hη),
    hc.eventually (gt_mem_nhds (show 0 < η / 4 by positivity))]
    with h hh ha hd f hf hb hi hn hm
  have hψ : ‖(ψ h).val‖ = 1 := hu h hh
  have hφ : ‖(φ h).val‖ = 1 := hp.unit h hh
  have he : ‖(ψ h).val - (φ h).val‖ < η / 4 := hd
  refine (Shear.compare _ (operator_norm f hf hb) hψ hφ).trans ?_
  linarith only [he, ha f hf hb hi hn hm]

/-- Retain each positive parameter where the cut is nonzero. On the rest
of the real line use one fixed positive parameter with nonzero cut. -/
theorem normalize_family {x y : ℝ → ↥neutral} (hy : Localized α y)
    (hc : Tendsto (fun h => ‖x h - y h‖) (𝓝[>] 0) (𝓝 0)) :
    ∃ t : ℝ → ℝ, t =ᶠ[𝓝[>] 0] id ∧ (∀ h, ‖normalize (x (t h))‖ = 1) ∧
      Localized α (fun h => normalize (x (t h))) := by
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ 0 < ‖x h‖ := by
    filter_upwards [self_mem_nhdsWithin, hc.eventually (gt_mem_nhds zero_lt_one)] with h hh hu
    refine ⟨hh, norm_pos_iff.mpr fun he => ?_⟩
    have hl : ‖x h - y h‖ < 1 := hu
    rw [he, zero_sub, norm_neg, hy.unit h hh] at hl
    exact lt_irrefl _ hl
  obtain ⟨h₀, _, h₀x⟩ := hp.exists
  let t (h : ℝ) := if 0 < h ∧ 0 < ‖x h‖ then h else h₀
  have ht : t =ᶠ[𝓝[>] 0] id := hp.mono fun _ hh => if_pos hh
  have hu (h : ℝ) : ‖normalize (x (t h))‖ = 1 := by
    apply normalize_unit
    unfold t
    split
    · rename_i hh
      exact hh.2
    · exact h₀x
  refine ⟨t, ht, hu, localized_of_close hy (fun h _ => hu h) ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [mul_zero] using hc.const_mul 2)
  filter_upwards [hp, ht] with h hh he
  rw [he, id_eq]
  exact normalize_distance hh.2 (hy.unit _ hh.1)

#print axioms normalize_distance
#print axioms localized_of_close
#print axioms normalize_family
end ADM.Quantum.AntiWick.Infinite.Packet.Capped
