import SliceContinuousRealizationSmooth

/-! # Actual spectrum of the multiplication readout -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair Filter Sample
open Sample.Binary (site)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000
open MeasureTheory Shift Direct
namespace Realization
namespace Integral

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    {κ : ℝ → Ω} (hc : Continuous κ)

theorem approximate (f : C(Ω,ℝ)) (r : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ ψ : H, ‖ψ‖ = 1 ∧
      ‖(readout hc).avg f ψ - (f (κ r):ℂ) • ψ‖ < δ := by
  let w := Shift.realSymbol (fun t => f (κ t)) (f.continuous.comp hc)
    (show ∃ C : ℝ, ∀ t, |f (κ t)| ≤ C from
      ⟨‖f‖,fun t => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _⟩)
  have he : ∀ᶠ t in 𝓝 r, ‖w t - w r‖ < δ/2 :=
    (w.continuous.sub continuous_const).norm.continuousAt.eventually
      (gt_mem_nhds (by simpa using half_pos hd))
  obtain ⟨ψ,hψ,hs⟩ := Shift.exists_localized_near he
  have hl := Shift.multiplier_error_on w hs (c:=w r) (ε:=δ/2)
    (fun _ ht => le_of_lt ht)
  rw [hψ,mul_one] at hl
  exact ⟨ψ,hψ,hl.trans_lt (half_lt_self hd)⟩

theorem spectrum_mem (f : C(Ω,ℝ)) (r : ℝ) :
    f (κ r) ∈ spectrum ℝ ((readout hc).avg f) := by
  let K := algebraMap ℝ (Op H) (f (κ r)) - (readout hc).avg f
  rw [spectrum.mem_iff]
  rintro ⟨u,hu⟩
  let B : Op H := ↑(u⁻¹)
  have hB : B * K = 1 := by unfold K; rw [← hu]; exact u.inv_val
  have hp : 0 < ‖B‖ + 1 := by positivity
  obtain ⟨ψ,hψ,he⟩ := approximate hc f r (δ:=1/(‖B‖+1)) (by positivity)
  have ha : ‖K ψ‖ < 1/(‖B‖+1) := by
    change ‖f (κ r) • ψ - (readout hc).avg f ψ‖ < _
    rw [norm_sub_rev,← Complex.coe_smul]
    exact he
  have hb := B.le_opNorm (K ψ)
  rw [← ContinuousLinearMap.mul_apply,hB,ContinuousLinearMap.one_apply,hψ] at hb
  nlinarith only [hb,(lt_div_iff₀ hp).mp ha,norm_nonneg (K ψ)]

theorem spectrum_eq (hκ : Function.Surjective κ) (f : C(Ω,ℝ)) :
    spectrum ℝ ((readout hc).avg f) = Set.range f := by
  ext y
  constructor
  · intro hy
    by_contra hn
    have hne (ξ : Ω) : y - f ξ ≠ 0 := sub_ne_zero.mpr fun h => hn ⟨ξ,h.symm⟩
    let a := y • (1:C(Ω,ℝ)) - f
    let g : C(Ω,ℝ) := ⟨fun ξ => (y - f ξ)⁻¹,
      (continuous_const.sub f.continuous).inv₀ hne⟩
    have hm : a * g = 1 := by
      ext ξ
      change (y * 1 - f ξ) * (y - f ξ)⁻¹ = 1
      rw [mul_one,mul_inv_cancel₀ (hne ξ)]
    have he : (readout hc).avg a = algebraMap ℝ (Op H) y - (readout hc).avg f := by
      unfold a
      rw [map_sub,map_smul,(readout hc).one]
      rfl
    apply (spectrum.mem_iff.mp hy)
    rw [← he]
    refine ⟨⟨_,(readout hc).avg g,?_,?_⟩,rfl⟩
    · rw [← readout_exact,hm,(readout hc).one]
    · rw [← readout_exact,mul_comm,hm,(readout hc).one]
  · rintro ⟨ξ,rfl⟩
    obtain ⟨r,rfl⟩ := hκ ξ
    exact spectrum_mem hc f r

#print axioms approximate
#print axioms spectrum_mem
#print axioms spectrum_eq
end Integral
end Realization
end ADM.Slice.ContinuousMeter
