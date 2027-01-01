import SliceAdmissibleRealizeBoth
import SliceContinuousRealizationSpectrum

/-! # Faithful mixed-orientation spectra when both half-lines cover the compact band -/
noncomputable section
namespace ADM.Slice.LocalAction.Realize

open Filter Set Pair MeasureTheory Direct
open ContinuousMeter (Readout Admissible Along SmoothFamily)
open ContinuousMeter.Realization.Integral
open Sample.Binary (site)
open Endpoint.TwoSite (Pulses probe periodic)
open scoped Topology ContDiff Classical
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

namespace Both
open Shift (H)
open scoped InnerProductSpace


variable {b : Bundle}

def sample (b : Bundle) (r : ℝ) : Label b := (BinaryCell.tag r,index b r)

def CoversBoth (b : Bundle) : Prop := ∀ ξ, ∃ r : ℝ, r ≠ 0 ∧ sample b r = ξ

theorem device_ae (f : C(Label b,ℝ)) (ψ : H) :
    ⇑((device b).avg f ψ) =ᵐ[volume] fun r => (f (sample b r) : ℂ) * ψ r := by
  let x := (readout (index_cont b)).avg (side b true f) ψ
  let y := (readout (index_cont b)).avg (side b false f) ψ
  rw [device_apply]
  change ⇑(BinaryCell.P x + (y - BinaryCell.P y)) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add (BinaryCell.P x) (y - BinaryCell.P y),
    Lp.coeFn_sub y (BinaryCell.P y),BinaryCell.gate.acts x,BinaryCell.gate.acts y,
    readout_ae (index_cont b) (side b true f) ψ,
    readout_ae (index_cont b) (side b false f) ψ] with r ha hs hx hy h₁ h₂
  change x r = _ at h₁
  change y r = _ at h₂
  rw [ha,Pi.add_apply,hs,Pi.sub_apply,hx,hy]
  by_cases hr : r ≤ 0
  · simp [hr,h₁,sample,BinaryCell.tag,side_apply]
  · simp [hr,h₂,sample,BinaryCell.tag,side_apply]

theorem device_mul (f g : C(Label b,ℝ)) :
    (device b).avg (f*g) = (device b).avg f * (device b).avg g := by
  refine ContinuousLinearMap.ext fun ψ => Lp.ext ?_
  filter_upwards [device_ae (f*g) ψ,device_ae f ((device b).avg g ψ),device_ae g ψ]
    with r hs hf hg
  rw [hs,ContinuousLinearMap.mul_apply,hf,hg,ContinuousMap.mul_apply,Complex.ofReal_mul,
    mul_assoc]

theorem sample_near {r : ℝ} (hr : r ≠ 0) : ContinuousAt (sample b) r := by
  have ht : ContinuousAt BinaryCell.tag r := by
    rcases lt_or_gt_of_ne hr with h | h
    · exact (continuousAt_const (y:=true)).congr
        ((gt_mem_nhds h).mono (fun _ hx => by simp [BinaryCell.tag,le_of_lt hx]))
    · exact (continuousAt_const (y:=false)).congr
        ((lt_mem_nhds h).mono (fun _ hx => by simp [BinaryCell.tag,not_le.mpr hx]))
  exact ht.prodMk_nhds (index_cont b).continuousAt

theorem approximate (hc : CoversBoth b) (f : C(Label b,ℝ)) (ξ : Label b) {δ : ℝ} (hd : 0 < δ) :
    ∃ ψ : H, ‖ψ‖ = 1 ∧ ‖(device b).avg f ψ - (f ξ : ℂ) • ψ‖ < δ := by
  obtain ⟨r,hr,rfl⟩ := hc ξ
  let W := fun t : ℝ => (f (sample b t) : ℂ)
  have hw : ContinuousAt W r :=
    Complex.continuous_ofReal.continuousAt.comp (f.continuous.continuousAt.comp (sample_near hr))
  have he : ∀ᶠ t in 𝓝 r, ‖W t - W r‖ < δ/2 :=
    (hw.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simpa using half_pos hd))
  obtain ⟨ψ,hψ,hs⟩ := Shift.exists_localized_near he
  refine ⟨ψ,hψ,lt_of_le_of_lt (b:=δ/2 * ‖ψ‖) ?_ (by rw [hψ,mul_one]; exact half_lt_self hd)⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub ((device b).avg f ψ) (W r • ψ),device_ae f ψ,
    Lp.coeFn_smul (W r) ψ,hs] with t ht hv ha hh
  rw [ht,Pi.sub_apply,hv,ha,Pi.smul_apply,smul_eq_mul,←sub_mul,norm_mul]
  by_cases h : ‖W t - W r‖ < δ/2
  · exact mul_le_mul_of_nonneg_right h.le (norm_nonneg _)
  · rw [hh h,norm_zero,mul_zero,mul_zero]

theorem spectrum_mem (hc : CoversBoth b) (f : C(Label b,ℝ)) (ξ : Label b) :
    f ξ ∈ spectrum ℝ ((device b).avg f) := by
  let K := algebraMap ℝ (Op H) (f ξ) - (device b).avg f
  rw [spectrum.mem_iff]
  rintro ⟨u,hu⟩
  let B : Op H := ↑(u⁻¹)
  have hB : B * K = 1 := by unfold K; rw [← hu]; exact u.inv_val
  have hp : 0 < ‖B‖ + 1 := by positivity
  obtain ⟨ψ,hψ,he⟩ := approximate hc f ξ (δ:=1/(‖B‖+1)) (by positivity)
  have ha : ‖K ψ‖ < 1/(‖B‖+1) := by
    change ‖f ξ • ψ - (device b).avg f ψ‖ < _
    rw [norm_sub_rev,← Complex.coe_smul]
    exact he
  have hb := B.le_opNorm (K ψ)
  rw [← ContinuousLinearMap.mul_apply,hB,ContinuousLinearMap.one_apply,hψ] at hb
  nlinarith only [hb,(lt_div_iff₀ hp).mp ha,norm_nonneg (K ψ)]

theorem spectrum_eq (hc : CoversBoth b) (f : C(Label b,ℝ)) :
    spectrum ℝ ((device b).avg f) = Set.range f := by
  ext y
  constructor
  · intro hy
    by_contra hn
    have hne (ξ : Label b) : y - f ξ ≠ 0 := sub_ne_zero.mpr fun h => hn ⟨ξ,h.symm⟩
    let a := y • (1:C(Label b,ℝ)) - f
    let g : C(Label b,ℝ) := ⟨fun ξ => (y - f ξ)⁻¹,
      (continuous_const.sub f.continuous).inv₀ hne⟩
    have hm : a * g = 1 := by
      ext ξ
      change (y * 1 - f ξ) * (y - f ξ)⁻¹ = 1
      rw [mul_one,mul_inv_cancel₀ (hne ξ)]
    have he : (device b).avg a = algebraMap ℝ (Op H) y - (device b).avg f := by
      unfold a
      rw [map_sub,map_smul,(device b).one]
      rfl
    apply (spectrum.mem_iff.mp hy)
    rw [← he]
    refine ⟨⟨_,(device b).avg g,?_,?_⟩,rfl⟩
    · rw [← device_mul,hm,(device b).one]
    · rw [← device_mul,mul_comm,hm,(device b).one]
  · rintro ⟨ξ,rfl⟩
    exact spectrum_mem hc f ξ

theorem faithful (hc : CoversBoth b) : Function.Injective (device b).avg := by
  intro f g he
  have hz : (device b).avg (f-g) = (device b).avg 0 := by rw [map_sub,he,sub_self,map_zero]
  ext ξ
  have hs := spectrum_eq hc (f-g)
  rw [hz,spectrum_eq hc] at hs
  have hn : (f-g) ξ ∈ Set.range (0:C(Label b,ℝ)) := hs.symm ▸ Set.mem_range_self ξ
  exact sub_eq_zero.mp hn.choose_spec.symm

#print axioms device_ae
#print axioms device_mul
#print axioms approximate
#print axioms spectrum_eq
#print axioms faithful

end Both
end ADM.Slice.LocalAction.Realize
