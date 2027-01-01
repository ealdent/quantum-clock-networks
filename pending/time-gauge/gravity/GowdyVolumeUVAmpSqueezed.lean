import GowdyVolumeUVAmpSeries

/-! # Determinant-one oscillator vectors and exact overlaps

The normalization keeps the phase of the inverse first column.
Continuity requires the determinant identity only at the limiting pair. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

/-- The oscillator packet with column data (u,v). All coefficient and
normalization formulas below are on the determinant-one set. -/
def squeezed (u v : ℂ) : Oscillator := u⁻¹ • geometric (v/u)

variable {u v U V : ℂ}

private theorem admissible (h : ‖u‖^2 - ‖v‖^2 = 1) :
    u ≠ 0 ∧ ‖v/u‖ < 1 := by
  have hp : 0 < ‖u‖ := by nlinarith only [h,norm_nonneg u,sq_nonneg ‖v‖]
  refine ⟨norm_pos_iff.mp hp,?_⟩
  rw [norm_div,div_lt_one hp]
  nlinarith only [h,hp,norm_nonneg v]

theorem squeezed_apply (h : ‖u‖^2 - ‖v‖^2 = 1) (j : ℕ) :
    squeezed u v j = u⁻¹ * (v/u)^j := by
  rw [squeezed,lp.coeFn_smul,Pi.smul_apply,geometric_apply (admissible h).2,smul_eq_mul]

theorem squeezed_zero (h : ‖u‖^2 - ‖v‖^2 = 1) : squeezed u v 0 = u⁻¹ := by
  rw [squeezed_apply h,pow_zero,mul_one]

theorem tendsto_squeezed {ι : Type*} {l : Filter ι} {f g : ι → ℂ}
    (hf : Tendsto f l (𝓝 u)) (hg : Tendsto g l (𝓝 v)) (h : ‖u‖^2 - ‖v‖^2 = 1) :
    Tendsto (fun t => squeezed (f t) (g t)) l (𝓝 (squeezed u v)) := by
  obtain ⟨hu,hz⟩ := admissible h
  exact (hf.inv₀ hu).smul ((geometric_deriv hz).continuousAt.tendsto.comp (hg.div hf hu))

theorem continuous_squeezed {ι : Type*} [TopologicalSpace ι] {f g : ι → ℂ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ t, ‖f t‖^2 - ‖g t‖^2 = 1) :
    Continuous (fun t => squeezed (f t) (g t)) :=
  continuous_iff_continuousAt.mpr fun t => tendsto_squeezed (hf.tendsto t) (hg.tendsto t) (h t)

theorem squeezed_inner_hasSum (h : ‖u‖^2 - ‖v‖^2 = 1) (H : ‖U‖^2 - ‖V‖^2 = 1) :
    HasSum (fun j : ℕ => conj (u⁻¹) * U⁻¹ * (conj (v/u) * (V/U))^j)
      ⟪squeezed u v,squeezed U V⟫_ℂ := by
  refine (lp.hasSum_inner (𝕜 := ℂ) (squeezed u v) (squeezed U V)).congr_fun ?_
  intro j
  rw [squeezed_apply h,squeezed_apply H,RCLike.inner_apply,map_mul,map_pow,mul_pow]
  ring

theorem inner_squeezed (h : ‖u‖^2 - ‖v‖^2 = 1) (H : ‖U‖^2 - ‖V‖^2 = 1) :
    ⟪squeezed u v,squeezed U V⟫_ℂ = (conj u * U - conj v * V)⁻¹ := by
  obtain ⟨hu,hz⟩ := admissible h
  obtain ⟨hU,hZ⟩ := admissible H
  have he : ‖conj (v/u) * (V/U)‖ < 1 := by
    rw [norm_mul,Complex.norm_conj]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hz.le) hZ
  have hs := ((hasSum_geometric_of_norm_lt_one he).mul_left (conj (u⁻¹) * U⁻¹))
  rw [(squeezed_inner_hasSum h H).unique hs,map_inv₀,map_div₀,← mul_inv,← mul_inv]
  congr 1
  have hne : conj u ≠ 0 := (map_ne_zero _).mpr hu
  field_simp

theorem norm_squeezed (h : ‖u‖^2 - ‖v‖^2 = 1) : ‖squeezed u v‖ = 1 := by
  have hs := inner_squeezed h h
  rw [inner_self_eq_norm_sq_to_K,mul_comm (conj u),mul_comm (conj v),
    Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_sub,h,Complex.ofReal_one,inv_one,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,← Complex.ofReal_one] at hs
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ((Complex.ofReal_injective hs).trans
    (one_pow 2).symm)

#print axioms squeezed
#print axioms squeezed_apply
#print axioms squeezed_zero
#print axioms tendsto_squeezed
#print axioms continuous_squeezed
#print axioms squeezed_inner_hasSum
#print axioms inner_squeezed
#print axioms norm_squeezed

end ADM.Gowdy.VolumeUV
