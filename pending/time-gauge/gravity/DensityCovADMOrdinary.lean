import DensityCovADM
import DustKernel
import DustTowerEncoding

/-! # The ordinary lapse and the spatial dust sector

The ordinary unit-lapse operator preserves the exact spatial kernel.
Consequently a symmetric realization of the spatial generators kills
the positive-order tower in any core admitting all lapse smearings.
This contradicts even norm agreement with the dust Hilbert spaces.
-/
noncomputable section
namespace ADM.Quantum.DensityCov
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 205000
set_option maxHeartbeats 1000000

variable (u : Interaction) (Λ : ℝ) {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {J : Wave →ₗ[ℂ] E} {W : Submodule ℂ Wave} {p : Wave}

/-- These transitions are nonzero polynomial waves before taking the quotient. -/
theorem forced_null (hp : p ∈ spatialKernel) (hne : p ≠ 0)
    (hm : ∀ f, H u Λ f p ∈ W) (hd : ∀ X, SymmetricOn W J (D X))
    {f : R} (hf : f ≠ 0) : H u Λ f p ≠ 0 ∧ J (H u Λ f p) = 0 := by
  refine ⟨fun e => hne (H_injective u Λ f hf ?_),ordinary_null u Λ hp hm hd f⟩
  rw [e,map_zero]

theorem no_faithful (hp : p ∈ spatialKernel) (hne : p ≠ 0)
    (hm : ∀ f, H u Λ f p ∈ W) (hd : ∀ X, SymmetricOn W J (D X)) :
    ¬ Set.InjOn J (W : Set Wave) := by
  intro h
  obtain ⟨hn,hz⟩ := forced_null u Λ hp hne hm hd (f := 1) one_ne_zero
  exact hn (h (hm 1) W.zero_mem (hz.trans (map_zero J).symm))

/-- No normal symmetry or descent assumption. The unit-lapse tower
stays spatially invariant *before* taking the quotient. -/
theorem ordinary_tower (hp : p ∈ spatialKernel) (hw : p ∈ W)
    (hm : ∀ f {q}, q ∈ W → H u Λ f q ∈ W) (hd : ∀ X, SymmetricOn W J (D X))
    (n : ℕ) (f : R) : J (H u Λ f ((H u Λ 1 ^ n) p)) = 0 := by
  have hx : (H u Λ 1 ^ n) p ∈ spatialKernel ∧ (H u Λ 1 ^ n) p ∈ W := by
    induction n with
    | zero => simpa using And.intro hp hw
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply]
      exact ⟨H_unit_preserves u Λ ih.1,hm 1 ih.2⟩
  exact ordinary_null u Λ hx.1 (fun g => hm g hx.2) hd f

theorem ordinary_powers (hp : p ∈ spatialKernel) (hw : p ∈ W)
    (hm : ∀ f {q}, q ∈ W → H u Λ f q ∈ W) (hd : ∀ X, SymmetricOn W J (D X))
    (n : ℕ) : J ((H u Λ 1 ^ (n+1)) p) = 0 := by
  rw [pow_succ',Module.End.mul_apply]
  exact ordinary_tower u Λ hp hw hm hd n 1

/-- The specific vector in the dust sector where norm agreement fails. -/
theorem dust_mismatch (B : DustEnergy.Band) (q : spatialKernel) (hne : q ≠ 0)
    (hm : ∀ f, H u Λ f q.val ∈ W) (hd : ∀ X, SymmetricOn W J (D X)) :
    ‖J (reducedH u Λ q).val‖ < ‖(decomposition u Λ).encode B (reducedH u Λ q)‖ := by
  obtain ⟨hn,hz⟩ := forced_null u Λ q.property (fun h => hne (Subtype.ext h)) hm hd
    (f := 1) one_ne_zero
  rw [reducedH_apply,hz,norm_zero]
  apply norm_pos_iff.mpr
  intro e
  have he := (decomposition u Λ).encode_injective B
    (show (decomposition u Λ).encode B (reducedH u Λ q) =
      (decomposition u Λ).encode B 0 by rw [e,map_zero])
  exact hn (congrArg Subtype.val he)

/-- Even exact agreement of norms only on the spatial part of W is impossible. -/
theorem no_dust_extension (B : DustEnergy.Band)
    (hm : ∀ f, H u Λ f spatialSeed.val ∈ W) (hd : ∀ X, SymmetricOn W J (D X)) :
    ¬ ∀ q : spatialKernel, q.val ∈ W → ‖J q.val‖ = ‖(decomposition u Λ).encode B q‖ := by
  intro h
  exact (dust_mismatch u Λ B spatialSeed spatialSeed_ne_zero hm hd).ne
    (h (reducedH u Λ spatialSeed) (hm 1))

#print axioms forced_null
#print axioms no_faithful
#print axioms ordinary_tower
#print axioms ordinary_powers
#print axioms dust_mismatch
#print axioms no_dust_extension
end ADM.Quantum.DensityCov
