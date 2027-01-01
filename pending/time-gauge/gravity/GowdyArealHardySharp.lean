import GowdyArealHardyPacket

/-! # No sharp effect with the same probabilities

An orthogonal projection on the positive-energy space can be extended to
the ambient space by projecting its input first. Only its behavior on
positive-energy vectors is constrained below. Polarization of the unit
probabilities would force such a projection to equal the compression. -/

noncomputable section
namespace ADM.Gowdy.ArealHardy
open History MeasureTheory Set Filter ArealEnergy ArealFourier ArealWindow
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {S : Set ℝ}

private theorem rescale (hS : MeasurableSet S) (B : Kin E →L[ℂ] Kin E)
    (hprob : ∀ x : Kin E, Positive x → ‖x‖ = 1 → ‖B x‖^2 = ‖event hS (fourier.symm x)‖^2)
    (x : Kin E) (hx : Positive x) : ‖B x‖^2 = ‖read hS x‖^2 := by
  by_cases h : x = 0
  · simp [h]
  have hn := norm_ne_zero_iff.mpr h
  let c := (‖x‖ : ℂ)⁻¹
  have hc : ‖c‖ = ‖x‖⁻¹ := by
    dsimp only [c]
    rw [norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have hh : Positive (c • x) := by
    rw [← pos_eq hx,← map_smul]
    exact pos_positive _
  have h₁ := hprob (c • x) hh (by rw [norm_smul,hc,inv_mul_cancel₀ hn])
  have h₂ : ‖B (c • x)‖^2 = ‖read hS (c • x)‖^2 := by
    rw [read_apply,LinearIsometryEquiv.norm_map,h₁]
  rw [map_smul,map_smul,norm_smul,norm_smul,mul_pow,mul_pow,hc] at h₂
  exact mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero hn)) h₂

theorem projection_unique (hS : MeasurableSet S) (B : Kin E →L[ℂ] Kin E)
    (hp : ∀ x, Positive x → Positive (B x))
    (hi : ∀ x, Positive x → B (B x) = B x)
    (hs : ∀ x y, Positive x → Positive y → ⟪B x,y⟫_ℂ = ⟪x,B y⟫_ℂ)
    (hprob : ∀ x : Kin E, Positive x → ‖x‖ = 1 → ‖B x‖^2 = ‖event hS (fourier.symm x)‖^2)
    (x : Kin E) (hx : Positive x) : B x = compress hS x := by
  have he : (pos.comp (B.comp pos)).toLinearMap = (compress hS).toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro y
    change ⟪pos (B (pos y)),y⟫_ℂ = ⟪pos (read hS (pos y)),y⟫_ℂ
    rw [pos_inner,pos_inner]
    have hy := pos_positive y
    calc
      _ = ⟪B (pos y),B (pos y)⟫_ℂ := by
        rw [← hs (B (pos y)) (pos y) (hp _ hy) hy,hi _ hy]
      _ = ⟪read hS (pos y),read hS (pos y)⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
          ← RCLike.ofReal_pow,← RCLike.ofReal_pow,rescale hS B hprob _ hy]
      _ = _ := by rw [← read_inner,read_idem]
  have he' : pos (B (pos x)) = compress hS x := LinearMap.congr_fun he x
  rwa [pos_eq hx,pos_eq (hp x hx)] at he'

/-- Some bounded event has no realization by a projection with the same
statistics on every unit positive-energy input. -/
theorem no_sharp_effect [Nontrivial E] :
    ∃ (S : Set ℝ) (hS : MeasurableSet S), Bornology.IsBounded S ∧
      ¬∃ B : Kin E →L[ℂ] Kin E,
        (∀ x, Positive x → Positive (B x)) ∧
        (∀ x, Positive x → B (B x) = B x) ∧
        (∀ x y, Positive x → Positive y → ⟪B x,y⟫_ℂ = ⟪x,B y⟫_ℂ) ∧
        ∀ x : Kin E, Positive x → ‖x‖ = 1 → ‖B x‖^2 = ‖event hS (fourier.symm x)‖^2 := by
  obtain ⟨x,hx,hn⟩ := positive_unit (E := E)
  obtain ⟨S,hS,hb,_,hne⟩ := bounded_nonprojective hx hn
  refine ⟨S,hS,hb,?_⟩
  rintro ⟨B,hp,hi,hs,hprob⟩
  have hu := projection_unique hS B hp hi hs hprob
  apply hne
  rw [← hu x hx,← hu _ (hp _ hx),hi _ hx]

#print axioms projection_unique
#print axioms no_sharp_effect

end ADM.Gowdy.ArealHardy
