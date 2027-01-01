import GowdyVolumeCompressHalf

/-! # Detecting unsharpness through an isometric inclusion

Only the diagonal probability law and symmetry of the compressed effect
are required. A single unit vector orthogonal to the embedded space detects
a lower bound for its idempotence defect. -/

noncomputable section
namespace ADM.Gowdy.VolumeCompress
open History MeasureTheory Set Filter ArealEnergy ArealFourier ArealWindow ArealHardy
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

section Compression

variable (V : H →ₗᵢ[ℂ] K) (R : K →L[ℂ] K) (B : H →L[ℂ] H)
  (hR : ∀ u v, ⟪R u,v⟫_ℂ = ⟪u,R v⟫_ℂ) (hR₂ : ∀ u, R (R u) = R u)
  (hB : ∀ u v, ⟪B u,v⟫_ℂ = ⟪u,B v⟫_ℂ)
  (hlaw : ∀ u, (⟪u,B u⟫_ℂ).re = ‖R (V u)‖^2)

include hR hR₂ hB hlaw

theorem compression_defect (x : H) :
    (⟪x,B x - B (B x)⟫_ℂ).re = ‖R (V x) - V (B x)‖^2 := by
  have h : (⟪R (V x),V (B x)⟫_ℂ).re = ‖B x‖^2 := by
    have he := hlaw (x+B x)
    rw [map_add,inner_add_left,inner_add_right,inner_add_right,
      ← hB x (B x),map_add,map_add,norm_add_sq (𝕜 := ℂ)] at he
    have hb : (⟪B x,B x⟫_ℂ).re = ‖B x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    simp only [Complex.add_re,hb,hlaw] at he
    rw [hR]
    rw [hR (V x) (R (V (B x))),hR₂,RCLike.re_to_complex] at he
    linarith
  rw [inner_sub_right,Complex.sub_re,hlaw,← hB x (B x),
    norm_sub_sq (𝕜 := ℂ),RCLike.re_to_complex,h,V.norm_map]
  have ht : (⟪B x,B x⟫_ℂ).re = ‖B x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [ht]
  ring

theorem compression_certificate (x : H) {u : K} (hu : ‖u‖ = 1)
    (ho : ∀ y, ⟪u,V y⟫_ℂ = 0) :
    ‖⟪u,R (V x)⟫_ℂ‖^2 ≤ (⟪x,B x - B (B x)⟫_ℂ).re := by
  rw [compression_defect V R B hR hR₂ hB hlaw]
  have h := norm_inner_le_norm (𝕜 := ℂ) u (R (V x) - V (B x))
  rw [inner_sub_right,ho,sub_zero,hu,one_mul] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem compression_idem_iff :
    (∀ x : H, B (B x) = B x) ↔ ∀ x, R (V x) = V (B x) := by
  constructor
  · intro hb x
    have h := compression_defect V R B hR hR₂ hB hlaw x
    rw [hb,sub_self,inner_zero_right,Complex.zero_re] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm))
  · intro h x
    apply V.injective
    rw [← h,← h,hR₂]

end Compression

theorem included_defect (c : ℝ) (V : H →ₗᵢ[ℂ] Kin E) (B : H →L[ℂ] H)
    (hp : ∀ y, pos (V y) = V y)
    (hB : ∀ u v, ⟪B u,v⟫_ℂ = ⟪u,B v⟫_ℂ)
    (hlaw : ∀ u, (⟪u,B u⟫_ℂ).re = ‖Q c (V u)‖^2)
    {x : H} {v : E} (hv : ‖v‖ = 1) (hx : V x = incoming c v) :
    ‖x‖ = 1 ∧ (⟪x,B x⟫_ℂ).re = 1/2 ∧
      (1 / Real.pi)^2 ≤ (⟪x,B x - B (B x)⟫_ℂ).re := by
  refine ⟨by rw [← V.norm_map x,hx,incoming_norm,hv],?_,?_⟩
  · have h := incoming_probability c v
    rw [A_mean,incoming_pos,hv,one_pow] at h
    rw [hlaw,hx,h]
  · have ho (y : H) : ⟪comparison c v,V y⟫_ℂ = 0 := by
      rw [← hp y,← pos_inner,comparison_pos,inner_zero_left]
    have h := compression_certificate V (Q c) B (Q_inner c) (Q_idem c) hB hlaw x
      ((comparison_norm c v).trans hv) ho
    rw [hx,coefficient,inner_self_eq_norm_sq_to_K,hv,RCLike.ofReal_one,one_pow,mul_one,
      norm_div,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le] at h
    exact h

#print axioms compression_defect
#print axioms compression_certificate
#print axioms compression_idem_iff
#print axioms included_defect

end ADM.Gowdy.VolumeCompress
