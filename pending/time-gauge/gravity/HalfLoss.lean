import HalfWitness
import HalfWardSpan

/-! # A nonzero subspace that spatial symmetry has to erase -/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 255000
set_option maxHeartbeats 1150000

variable {u : Interaction} {Λ : ℝ} (s : Reference (effective u Λ))
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

include s in
theorem defectSpan_ne_bot : defectSpan u Λ ≠ ⊥ := by
  intro h
  have a := in_defectSpan u Λ 1 (sn 0) (sn 0)
  rw [h,Submodule.mem_bot] at a
  exact defect_ne s sine_gradient a

theorem on_tests (J : Tests u Λ →ₗ[ℂ] E)
    (hd : ∀ X p q, ⟪J (spatialOp s X p),J q⟫_ℂ = ⟪J p,J (spatialOp s X q)⟫_ℂ)
    (f k h : R) :
    J (normalOp s f (normalOp s k (normalOp s h (start _)))) =
      J (normalOp s k (normalOp s f (normalOp s h (start _)))) := by
  obtain ⟨K,hK⟩ := J.exists_extend
  have e (p : Tests u Λ) : K p.val = J p := LinearMap.congr_fun hK p
  have hs (X) : DensityCov.SymmetricOn (domain (Allowed (effective u Λ))) K (D X) := by
    intro p q hp hq
    have he := hd X ⟨p,hp⟩ ⟨q,hq⟩
    simp only [← e] at he
    exact he
  rw [← sub_eq_zero,← map_sub,← e]
  exact defect_null u Λ (fun a b c => defect_mem a b c s) K hs f k h

theorem no_faithful (J : Tests u Λ →ₗ[ℂ] E)
    (hd : ∀ X p q, ⟪J (spatialOp s X p),J q⟫_ℂ = ⟪J p,J (spatialOp s X q)⟫_ℂ) :
    ¬ Function.Injective J :=
  fun hi => restricted_noncommuting s sine_gradient
    (hi (on_tests s J hd 1 (sn 0) (sn 0)))

#print axioms defectSpan_ne_bot
#print axioms on_tests
#print axioms no_faithful
end ADM.Quantum.Half
