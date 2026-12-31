import SliceHardyBudgetEnergy
import GowdyWeylLower

/-! # Dilation of positive Fourier bands and localized input intervals -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Gowdy.Weyl GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {T a b : ℝ}

def dilate (hT : 0 < T) : Unitary := lowerU hT.ne' 0

theorem dilate_ae (hT : 0 < T) (ξ : H) :
    ⇑(dilate hT ξ) =ᵐ[volume] fun r : ℝ => ((Real.sqrt T)⁻¹ : ℝ) * ξ (r/T) := by
  filter_upwards [lowerU_ae hT.ne' 0 ξ] with r hr
  rw [dilate,hr,transformed,zero_mul,zero_div,phase_zero,mul_one,abs_of_pos hT]

theorem dilate_W (hT : 0 < T) (q p : ℝ) (ξ : H) :
    dilate hT (W q p ξ) = W (T*q) (p/T) (dilate hT ξ) := by
  simpa only [dilate,lower,Gowdy.UV.Step.top,Gowdy.UV.Step.bot,zero_mul,add_zero,
    zero_add,mul_one,div_eq_inv_mul] using lowerU_implements hT.ne' 0 q p ξ

/-- Weyl covariance determines the Fourier dilation up to an irrelevant common phase. -/
theorem dilate_fourier (hT : 0 < T) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ ξ : H, fourier (dilate hT ξ) =
      c • dilate (inv_pos.mpr hT) (fourier ξ) := by
  let A : Unitary := (dilate hT).trans fourier
  let B : Unitary := fourier.trans (dilate (inv_pos.mpr hT))
  have hA (q p : ℝ) (ξ : H) : A (W q p ξ) = W (p/T) (-(T*q)) (A ξ) := by
    change fourier (dilate hT (W q p ξ)) = W _ _ (fourier (dilate hT ξ))
    rw [dilate_W,fourier_W]
  have hB (q p : ℝ) (ξ : H) : B (W q p ξ) = W (p/T) (-(T*q)) (B ξ) := by
    change dilate (inv_pos.mpr hT) (fourier (W q p ξ)) =
      W _ _ (dilate (inv_pos.mpr hT) (fourier ξ))
    rw [fourier_W,dilate_W,← div_eq_inv_mul,div_inv_eq_mul,neg_mul,mul_comm q]
  have hc (q p : ℝ) (ξ : H) :
      (A.trans B.symm) (W q p ξ) = W q p ((A.trans B.symm) ξ) := by
    apply B.injective
    change B (B.symm (A (W q p ξ))) = B (W q p (B.symm (A ξ)))
    rw [B.apply_symm_apply,hA,hB,B.apply_symm_apply]
  obtain ⟨c,hn,h⟩ := schur _ hc
  refine ⟨c,hn,fun ξ => ?_⟩
  have he : B.symm (A ξ) = c • ξ := h ξ
  change A ξ = c • B ξ
  rw [← B.apply_symm_apply (A ξ),he,map_smul]

private theorem ae_div (hT : 0 < T) {P : ℝ → Prop} (h : ∀ᵐ r ∂volume, P r) :
    ∀ᵐ r ∂volume, P (r/T) := by
  simpa only [smul_eq_mul,div_eq_inv_mul] using
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hT.ne')).ae h

theorem dilate_support (hT : 0 < T) {ξ : H}
    (hp : Shift.Supported (Icc a b) ξ) :
    Shift.Supported (Icc (a*T) (b*T)) (dilate hT ξ) := by
  filter_upwards [dilate_ae hT ξ,ae_div hT hp] with r hr hh h
  have he : r/T ∉ Icc a b := fun h' =>
    h ⟨(le_div_iff₀ hT).mp h'.1,(div_le_iff₀ hT).mp h'.2⟩
  rw [hr,hh he,mul_zero]

theorem dilate_center (hT : 0 < T) {ξ : H}
    (hp : Shift.Supported (Family.center 1) ξ) :
    Shift.Supported (Family.center T) (dilate hT ξ) := by
  simpa only [Family.center,neg_mul,one_div,inv_mul_eq_div] using dilate_support hT hp

theorem dilate_band (hT : 0 < T) {ξ : H}
    (hp : Shift.Supported (Icc a b) (fourier ξ)) :
    Shift.Supported (Icc (a/T) (b/T)) (fourier (dilate hT ξ)) := by
  obtain ⟨c,_,h⟩ := dilate_fourier hT
  have hs := dilate_support (inv_pos.mpr hT) hp
  rw [h,div_eq_mul_inv,div_eq_mul_inv]
  filter_upwards [Lp.coeFn_smul c (dilate (inv_pos.mpr hT) (fourier ξ)),hs] with r hr he h'
  rw [hr,Pi.smul_apply,he h',smul_zero]

/-- Dilation conjugates a scalar multiplier to another multiplier, with
no continuity or common representative hypothesis. -/
theorem dilate_conjugate (hT : 0 < T) (A : Pair.Op H) {f : ℝ → ℂ}
    (ha : ∀ ψ : H, ⇑(A ψ) =ᵐ[volume] fun r => f r * ψ r) :
    ∃ B : Pair.Op H, ‖B‖ ≤ ‖A‖ ∧
      (∀ ψ : H, ⇑(B ψ) =ᵐ[volume] fun r => f (r*T) * ψ r) ∧
      ∀ ψ : H, ⟪dilate hT ψ,A (dilate hT ψ)⟫_ℂ = ⟪ψ,B ψ⟫_ℂ := by
  let D := dilate hT
  let B := D.symm.toLinearIsometry.toContinuousLinearMap.comp
    (A.comp D.toLinearIsometry.toContinuousLinearMap)
  have he (ψ : H) : D (B ψ) = A (D ψ) := D.apply_symm_apply _
  refine ⟨B,?_,?_,?_⟩
  · apply B.opNorm_le_bound (norm_nonneg _)
    intro ψ
    rw [← D.norm_map (B ψ),he]
    exact (A.le_opNorm _).trans_eq (by rw [D.norm_map])
  · intro ψ
    have hv : ∀ᵐ r : ℝ ∂volume, B ψ (r/T) = f r * ψ (r/T) := by
      have hn : (((Real.sqrt T)⁻¹:ℝ):ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hT).ne')
      have hd := dilate_ae hT (B ψ)
      rw [show dilate hT = D from rfl,he] at hd
      filter_upwards [hd,ha (dilate hT ψ),dilate_ae hT ψ] with r hr hx hy
      apply mul_left_cancel₀ hn
      change A (dilate hT ψ) r = _ at hr
      rw [← hr,hx,hy,mul_left_comm]
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hT.ne').ae hv]
      with r hr
    simpa only [smul_eq_mul,mul_comm T r,mul_div_cancel_right₀ _ hT.ne'] using hr
  intro ψ
  rw [← D.inner_map_map ψ (B ψ),he]

theorem dilate_positive (hT : 0 < T) (x : Space) : dilate hT (embed x) ∈ positive := by
  obtain ⟨c,_,h⟩ := dilate_fourier hT
  rw [mem_iff,h]
  have h₁ := inv_pos.mpr hT
  filter_upwards [Lp.coeFn_smul c (dilate h₁ (fourier (embed x))),
    dilate_ae h₁ (fourier (embed x)),ae_div h₁ ((mem_iff (embed x)).mp x.property)]
    with r hs hd hx hr
  rw [hs,Pi.smul_apply,hd,hx (div_neg_of_neg_of_pos hr h₁),mul_zero,smul_zero]

/-- Time dilation on the actual positive-frequency Hilbert space. -/
def resize (hT : 0 < T) : Space →ₗᵢ[ℂ] Space where
  toFun x := ⟨dilate hT (embed x),dilate_positive hT x⟩
  map_add' x y := Subtype.ext ((congrArg _ (embed.map_add x y)).trans (map_add _ _ _))
  map_smul' c x := Subtype.ext ((congrArg _ (embed.map_smul c x)).trans (map_smul _ _ _))
  norm_map' x := ((dilate hT).norm_map (embed x)).trans (embed.norm_map x)

theorem resize_embed (hT : 0 < T) (x : Space) :
    embed (resize hT x) = dilate hT (embed x) := rfl

theorem resize_band (hT : 0 < T) {x : Space}
    (hp : Shift.Supported (Icc a b) (fourier (embed x))) :
    Shift.Supported (Icc (a/T) (b/T)) (fourier (embed (resize hT x))) :=
  dilate_band hT hp

#print axioms resize
#print axioms resize_band
#print axioms dilate_conjugate
#print axioms dilate_ae
#print axioms dilate_fourier
#print axioms dilate_center
#print axioms dilate_band

end ADM.Slice.Hardy
