import TorusShortMotion

/-! # Limits of transition amplitudes with moving preparation and detector -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}

variable {A : Family} {α : Labels} {L : ℝ} {p x : ℝ → ↥neutral}

theorem residual (ha : Stable A s) (hc : Center A s α L) (hp : Localized α p) :
    Tendsto (fun z : ℝ × ℝ =>
      ‖(A z.1).H (s+z.1*z.2) (p z.1) - (L:ℂ) • p z.1‖) zoom (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hd,hg⟩ := near ha hc hp (half_pos he)
  have ht : ∀ᶠ z : ℝ × ℝ in zoom, |z.1*z.2| < δ :=
    time_zero.abs.eventually (gt_mem_nhds (by simpa))
  filter_upwards [(tendsto_fst (g:=𝓝 (0:ℝ))).eventually hg,ht] with z hz ht'
  rw [dist_zero_right,norm_norm]
  exact (hz _ (by rwa [add_sub_cancel_left])).trans_lt (half_lt_self he)

theorem amplitude (ha : Stable A s) (hc : Center A s α L) (hp : Localized α p)
    (hu : ∀ h > 0, ‖x h‖ = 1) {w : ℂ} (hw : ∀ h > 0, ⟪p h,x h⟫_ℂ = w) (κ : ℝ) :
    Tendsto (fun z : ℝ × ℝ => ⟪p z.1,propagator A κ s z.1 z.2 (x z.1)⟫_ℂ) zoom (𝓝 w) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) ?_ (motion ha hc hu κ))
  have hh : ∀ᶠ z : ℝ × ℝ in zoom, 0 < z.1 := tendsto_fst.eventually self_mem_nhdsWithin
  filter_upwards [hh] with z hz
  rw [← hw _ hz,← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [hp.unit z.1 hz,one_mul])

theorem amplitude_H (ha : Stable A s) (hc : Center A s α L) (hp : Localized α p)
    (hu : ∀ h > 0, ‖x h‖ = 1) {w : ℂ} (hw : ∀ h > 0, ⟪p h,x h⟫_ℂ = w) (κ : ℝ) :
    Tendsto (fun z : ℝ × ℝ => ⟪p z.1,(A z.1).H (s+z.1*z.2)
      (propagator A κ s z.1 z.2 (x z.1))⟫_ℂ) zoom (𝓝 ((L:ℂ)*w)) := by
  let y (z : ℝ × ℝ) := propagator A κ s z.1 z.2 (x z.1)
  have ha' := (amplitude ha hc hp hu hw κ).const_mul (L:ℂ)
  have he : Tendsto (fun z : ℝ × ℝ => ⟪p z.1,(A z.1).H (s+z.1*z.2) (y z)⟫_ℂ -
      (L:ℂ) * ⟪p z.1,y z⟫_ℂ) zoom (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall
      fun _ => norm_nonneg _) ?_ (residual ha hc hp))
    have hh : ∀ᶠ z : ℝ × ℝ in zoom, 0 < z.1 := tendsto_fst.eventually self_mem_nhdsWithin
    filter_upwards [hh] with z hz
    have hy : ‖y z‖ = 1 := by unfold y; rw [propagator,Path.U_norm,hu _ hz]
    have hL : (L:ℂ) * ⟪p z.1,y z⟫_ℂ = ⟪(L:ℂ) • p z.1,y z⟫_ℂ := by
      rw [inner_smul_left,Complex.conj_ofReal]
    have eq : ⟪(A z.1).H (s+z.1*z.2) (p z.1),y z⟫_ℂ =
        ⟪p z.1,(A z.1).H (s+z.1*z.2) (y z)⟫_ℂ := ((A z.1).hermitian _).isSymmetric _ _
    rw [← eq,hL,← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [hy,mul_one])
  simpa only [y,zero_add,sub_add_cancel] using he.add ha'

#print axioms residual
#print axioms amplitude
#print axioms amplitude_H

end ADM.Quantum.TorusAtlas.Clip.Short
