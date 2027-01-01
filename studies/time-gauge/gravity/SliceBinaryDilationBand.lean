import SliceBinaryDilationScale

/-! # Smooth finite-band states with a scale-independent intrinsic noise witness -/
noncomputable section
namespace ADM.Slice.BinaryCell
open Set MeasureTheory Filter Pair Shift Hardy
open Gowdy.Weyl (fourier)
open GroupLaw (energy)
open scoped Topology InnerProductSpace InnerProduct ContDiff
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1350000

variable {T a b R B : ℝ}

theorem unit_band (ha : 0 ≤ a) (hab : a < b) :
    ∃ x : Space, ‖x‖ = 1 ∧ Supported (Icc a b) (fourier (embed x)) := by
  obtain ⟨ψ,hψ,hp⟩ := exists_localized hab
  have hm : fourier.symm ψ ∈ positive := by
    rw [mem_iff,fourier.apply_symm_apply]
    filter_upwards [hp] with r hr hn
    exact hr (fun h => (hn.trans_le ha).not_ge h.1)
  let x : Space := ⟨fourier.symm ψ,hm⟩
  have he : fourier (embed x) = ψ := fourier.apply_symm_apply _
  exact ⟨x,by rw [← embed.norm_map x,← fourier.norm_map (embed x),he,hψ],by rwa [he]⟩

theorem band_smooth {x : Space} (hp : Supported (Icc a b) (fourier (embed x))) :
    ContDiff ℝ ∞ (fun t : ℝ => Hardy.flow t x) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact Hardy.group.avg_orbit_cont _
  | succ n ih =>
    let z : ↥(GroupLaw.domain Hardy.flow) := ⟨x,band_domain hp⟩
    have hd (t : ℝ) : HasDerivAt (fun s => Hardy.flow s x)
        ((-Complex.I) • Hardy.flow t (energy Hardy.flow z)) t := Hardy.group.orbit_deriv z t
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t => (hd t).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun t => Hardy.flow t x) = fun t => (-Complex.I) • Hardy.flow t (energy Hardy.flow z)
      from funext fun t => (hd t).deriv]
    let A : Space →L[ℝ] Space :=
      ((-Complex.I) • (ContinuousLinearMap.id ℂ Space)).restrictScalars ℝ
    exact A.contDiff.comp (ih (band_energy z hp))

theorem noise_positive {x : Space} (hx : x ≠ 0) : 0 < (⟪x,(Q-Q*Q) x⟫_ℂ).re := by
  apply gate.strict _ _ hx
  · rw [interior_Iic]
    exact nonempty_Iio
  rw [compl_Iic,isOpen_Ioi.interior_eq]
  exact nonempty_Ioi

/-- In every band of a fixed frequency ratio, a smooth unit state has the
same strictly positive intrinsic variance. The generator norm is finite. -/
theorem high_band (hR : 1 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ B : ℝ, 0 < B → ∃ x : ↥(GroupLaw.domain Hardy.flow),
      ‖x.val‖ = 1 ∧ Supported (Icc B (R*B)) (fourier (embed x.val)) ∧
      (⟪x.val,energy Hardy.flow x⟫_ℂ).re ∈ Ioo B (R*B) ∧ ‖energy Hardy.flow x‖ ≤ R*B ∧
      (⟪x.val,(Q-Q*Q) x.val⟫_ℂ).re = c ∧ c ≤ ‖(Q-Q*Q) x.val‖ := by
  obtain ⟨z,hz,hb⟩ := unit_band zero_le_one hR
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  refine ⟨_,noise_positive hn,fun B hB => ?_⟩
  let hT := inv_pos.mpr hB
  have hp : Supported (Icc B (R*B)) (fourier (embed (resize hT z))) := by
    simpa only [div_inv_eq_mul,one_mul] using resize_band hT hb
  let x : ↥(GroupLaw.domain Hardy.flow) := ⟨resize hT z, band_domain hp⟩
  have h₁ : ‖x.val‖ = 1 := ((resize hT).norm_map z).trans hz
  have he : (⟪x.val,(Q-Q*Q) x.val⟫_ℂ).re = (⟪z,(Q-Q*Q) z⟫_ℂ).re :=
    congrArg Complex.re (noise_constant hT z).1
  refine ⟨x,h₁,hp,strict_band x h₁ hp,?_,he,?_⟩
  · exact (band_norm x hB.le hp).trans_eq (by rw [h₁,mul_one])
  rw [← he]
  exact (Complex.re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans_eq (by rw [h₁,one_mul]))

#print axioms unit_band
#print axioms band_smooth
#print axioms noise_positive
#print axioms high_band
end ADM.Slice.BinaryCell
