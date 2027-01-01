import SliceHardyBudgetEnergy

/-! # Reorienting a Hardy packet about either edge of a finite frequency band -/
noncomputable section
namespace ADM.Slice.Bandwidth
open MeasureTheory Set Filter GroupLaw Hardy
open Gowdy.Weyl (fourier phase phase_add phase_norm)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

abbrev Vector := ↥(GroupLaw.domain Hardy.flow)

def mean (x : Vector) : ℝ := (⟪x.val,energy Hardy.flow x⟫_ℂ).re

private def pull {g : ℝ → ℝ} (hg : MeasurePreserving g volume volume) :
    Shift.H →ₗᵢ[ℂ] Shift.H := Lp.compMeasurePreservingₗᵢ ℂ g hg

private theorem pull_ae {g : ℝ → ℝ} (hg : MeasurePreserving g volume volume) (v : Shift.H) :
    ⇑(pull hg v) =ᵐ[volume] fun r => v (g r) :=
  Lp.coeFn_compMeasurePreserving v hg

variable {B w p σ : ℝ} {g : ℝ → ℝ} {x y : Vector}

private theorem pull_flow (hg : MeasurePreserving g volume volume)
    (hg' : ∀ r, r = σ * (g r - p))
    (he : fourier (embed y.val) = pull hg (fourier (embed x.val))) (t : ℝ) :
    fourier (embed (Hardy.flow t y.val)) =
      phase (t*σ*p) • pull hg (fourier (embed (Hardy.flow (σ*t) x.val))) := by
  apply Lp.ext
  filter_upwards [fourier_flow t y.val, Lp.coeFn_smul (phase (t*σ*p))
    (pull hg (fourier (embed (Hardy.flow (σ*t) x.val)))), pull_ae hg (fourier (embed x.val)),
    pull_ae hg (fourier (embed (Hardy.flow (σ*t) x.val))),
    hg.quasiMeasurePreserving.ae_eq_comp (fourier_flow (σ*t) x.val)]
    with r hr hs ha hb hc
  simp only [Function.comp_apply] at hc
  rw [hr,hs,Pi.smul_apply,smul_eq_mul,he,ha,hb,hc,← mul_assoc,← phase_add]
  congr 2
  linear_combination -t * hg' r

private theorem pull_energy (hg : MeasurePreserving g volume volume)
    (hg' : ∀ r, r = σ * (g r - p))
    (he : fourier (embed y.val) = pull hg (fourier (embed x.val))) :
    fourier (embed (energy Hardy.flow y)) = (σ:ℂ) •
      (pull hg (fourier (embed (energy Hardy.flow x))) - (p:ℂ) • pull hg (fourier (embed x.val))) := by
  let v := pull hg (fourier (embed (energy Hardy.flow x)))
  let u := pull hg (fourier (embed x.val))
  apply Lp.ext
  filter_upwards [energy_fourier y, Lp.coeFn_smul (σ:ℂ) (v - (p:ℂ) • u),
    Lp.coeFn_sub v ((p:ℂ) • u), Lp.coeFn_smul (p:ℂ) u, pull_ae hg (fourier (embed x.val)),
    pull_ae hg (fourier (embed (energy Hardy.flow x))),
    hg.quasiMeasurePreserving.ae_eq_comp (energy_fourier x)] with r hr hs ht hu ha hb hc
  simp only [Function.comp_apply] at hc
  rw [hr,hs,Pi.smul_apply,smul_eq_mul,ht,Pi.sub_apply,hu,Pi.smul_apply,smul_eq_mul,he]
  dsimp only [u,v]
  rw [ha,hb,hc]
  have hk := congrArg Complex.ofReal (hg' r)
  rw [Complex.ofReal_mul,Complex.ofReal_sub] at hk
  linear_combination fourier (embed x.val) (g r) * hk

/-- Pull back the spectrum from the lower edge (σ=1) or the upper edge
(σ=-1). The mean is the signed distance from that edge. Moduli of returns
agree at the corresponding, possibly reversed, lags. -/
theorem recentered (hx : ‖x.val‖ = 1)
    (hp : Shift.Supported (Icc B (B+w)) (fourier (embed x.val)))
    (hg : MeasurePreserving g volume volume) (hg' : ∀ r, r = σ * (g r - p))
    (hband : ∀ r, g r ∈ Icc B (B+w) → r ∈ Icc 0 w) :
    ∃ y : Vector, ‖y.val‖ = 1 ∧ Shift.Supported (Icc 0 w) (fourier (embed y.val)) ∧
      mean y = σ * (mean x - p) ∧
      ∀ t, ‖⟪y.val,Hardy.flow t y.val⟫_ℂ‖ = ‖⟪x.val,Hardy.flow (σ*t) x.val⟫_ℂ‖ := by
  let v := pull hg (fourier (embed x.val))
  have hs : Shift.Supported (Icc 0 w) v := by
    filter_upwards [pull_ae hg (fourier (embed x.val)),
      hg.quasiMeasurePreserving.ae hp] with r hr he hr'
    exact hr.trans (he (fun h => hr' (hband r h)))
  have hi : fourier.symm v ∈ positive := by
    rw [mem_iff,LinearIsometryEquiv.apply_symm_apply]
    filter_upwards [hs] with r hr hn
    exact hr (fun h => hn.not_ge h.1)
  let y₀ : Space := ⟨_,hi⟩
  have he : fourier (embed y₀) = pull hg (fourier (embed x.val)) := fourier.apply_symm_apply v
  have hy : Shift.Supported (Icc 0 w) (fourier (embed y₀)) := by rw [he]; exact hs
  let y : Vector := ⟨y₀,band_domain hy⟩
  change fourier (embed y.val) = _ at he
  refine ⟨y,?_,hy,?_,?_⟩
  · rw [← embed.norm_map,← fourier.norm_map,he,LinearIsometry.norm_map,
      LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,hx]
  · unfold mean
    rw [← embed.inner_map_map y.val,← fourier.inner_map_map, pull_energy hg hg' he,he,
      inner_smul_right,inner_sub_right,inner_smul_right,LinearIsometry.inner_map_map,
      LinearIsometry.inner_map_map,LinearIsometryEquiv.inner_map_map,LinearIsometry.inner_map_map,
      LinearIsometryEquiv.inner_map_map,LinearIsometry.inner_map_map,inner_self_eq_norm_sq_to_K,hx]
    simp
  · intro t
    rw [← embed.inner_map_map y.val,← fourier.inner_map_map,pull_flow hg hg' he,he,
      inner_smul_right,LinearIsometry.inner_map_map,LinearIsometryEquiv.inner_map_map,
      LinearIsometry.inner_map_map,norm_mul,phase_norm,one_mul]

#print axioms recentered
end ADM.Slice.Bandwidth
