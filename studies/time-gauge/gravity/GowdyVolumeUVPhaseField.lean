import GowdyVolumeUVPhaseFieldLocal
import GowdyWeylGaussian

/-! # A common scalar phase on the vacuum line

A single packet with nonzero envelope almost everywhere suffices.
Its outgoing-to-incoming ratio is taken to be one on the exceptional
null set. The scalar phase can then be used on a packet wherever that
packet lies in the vacuum line.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUVPhaseField
open History MeasureTheory Filter ArealWindow
open ArealFourier (tensor tensor_ae)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {Ω : E} {R : Product.Op (Kin E)}

theorem phase_field_of_test (hΩ : ‖Ω‖ = 1)
    (hloc : ∀ x : Kin E, ∀ᵐ k : ℝ, x k = 0 → R x k = 0)
    {f g : Weyl.H} (hf : ∀ᵐ k : ℝ, f k ≠ 0) (ht : R (tensor f Ω) = tensor g Ω) :
    ∃ L : ℝ → ℂ, Measurable L ∧ (∀ k, ‖L k‖ = 1) ∧
      ∀ x : Kin E, ∀ᵐ k : ℝ, ∀ z : ℂ, x k = z • Ω → R x k = L k • x k := by
  classical
  let u (k : ℝ) := g k / f k
  have hu : Measurable u :=
    (Lp.stronglyMeasurable g).measurable.div (Lp.stronglyMeasurable f).measurable
  have hl : VolumeUVZeno.Locality (fun _ _ => R) := fun _ _ => hloc
  have hn : ∀ᵐ k : ℝ, ‖u k‖ = 1 := by
    filter_upwards [hf, hl.norm_ae 0 0 (tensor f Ω), tensor_ae f Ω, tensor_ae g Ω]
      with k hk h h₁ h₂
    change ‖R (tensor f Ω) k‖ = _ at h
    rw [ht, h₁, h₂, norm_smul, norm_smul, hΩ, mul_one, mul_one] at h
    unfold u
    rw [norm_div, h, div_self (norm_ne_zero_iff.mpr hk)]
  let L (k : ℝ) := if ‖u k‖ = 1 then u k else 1
  refine ⟨L, Measurable.ite (measurableSet_eq_fun hu.norm measurable_const) hu
    measurable_const, ?_, ?_⟩
  · intro k
    unfold L
    split
    · assumption
    exact norm_one
  intro x
  filter_upwards [hf, hn, tensor_ae f Ω, tensor_ae g Ω, dependence_ae hloc x (tensor f Ω)]
    with k hk h h₁ h₂ hd
  intro z hz
  have he : x k = (z/f k) • tensor f Ω k := by
    rw [hz, h₁, smul_smul, div_mul_cancel₀ _ hk]
  have hw : L k = g k / f k := if_pos h
  rw [hd _ he, ht, h₂, hz, hw, smul_smul, smul_smul]
  congr 1
  ring

theorem phase_field_strong (hΩ : ‖Ω‖ = 1)
    (hloc : ∀ x : Kin E, ∀ᵐ k : ℝ, x k = 0 → R x k = 0)
    (ht : ∀ f : Weyl.H, ∃ g : Weyl.H, R (tensor f Ω) = tensor g Ω) :
    ∃ L : ℝ → ℂ, Measurable L ∧ (∀ k, ‖L k‖ = 1) ∧
      ∀ x : Kin E, ∀ᵐ k : ℝ, ∀ z : ℂ, x k = z • Ω → R x k = L k • x k := by
  obtain ⟨g,hg⟩ := ht Weyl.vacuum
  exact phase_field_of_test hΩ hloc Weyl.vacuum_ne hg

theorem phase_field (hΩ : ‖Ω‖ = 1)
    (hloc : ∀ x : Kin E, ∀ᵐ k : ℝ, x k = 0 → R x k = 0)
    (ht : ∀ f : Weyl.H, ∃ g : Weyl.H, R (tensor f Ω) = tensor g Ω) :
    ∃ L : ℝ → ℂ, (∀ᵐ k : ℝ, ‖L k‖ = 1) ∧
      ∀ f : Weyl.H, ∀ᵐ k : ℝ, R (tensor f Ω) k = L k • tensor f Ω k := by
  obtain ⟨L, _, hL, hh⟩ := phase_field_strong hΩ hloc ht
  refine ⟨L, Eventually.of_forall hL, ?_⟩
  intro f
  filter_upwards [hh (tensor f Ω), tensor_ae f Ω] with k h hk
  exact h (f k) hk

theorem phase_field_unique (hΩ : ‖Ω‖ = 1) {L B : ℝ → ℂ}
    (hL : ∀ f : Weyl.H, ∀ᵐ k : ℝ, R (tensor f Ω) k = L k • tensor f Ω k)
    (hB : ∀ f : Weyl.H, ∀ᵐ k : ℝ, R (tensor f Ω) k = B k • tensor f Ω k) :
    L =ᵐ[volume] B := by
  filter_upwards [hL Weyl.vacuum, hB Weyl.vacuum, tensor_ae Weyl.vacuum Ω, Weyl.vacuum_ne]
    with k hl hb ht hn
  have he := hl.symm.trans hb
  rw [ht, smul_smul, smul_smul] at he
  have h := congrArg (fun x => ⟪Ω,x⟫_ℂ) he
  dsimp only at h
  rw [VolumeUVZeno.project_inner hΩ, VolumeUVZeno.project_inner hΩ] at h
  exact mul_right_cancel₀ hn h

#print axioms phase_field_of_test
#print axioms phase_field_strong
#print axioms phase_field
#print axioms phase_field_unique

end ADM.Gowdy.VolumeUVPhaseField
