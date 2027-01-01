import Factor

/- When does the rest change? If and only if the clock and the rest are entangled. The questions decide what the clock and the rest are, so this is a fact. -/
namespace Woven
open Overlap Division Factor TensorProduct

variable {F R J S S' : Type*} [Field F] [AddCommGroup J] [Module F J] [AddCommGroup S] [Module F S] [AddCommGroup S'] [Module F S'] {D : Dial F R J S} {D' : Dial F R J S'}

theorem get_val (e : (Clock D ⊗[F] S) ≃ₗ[F] Reached D) (he : ∀ s u, (e (⟨ket D s, ket_mem D s⟩ ⊗ₜ u) : J) = D.put s u) (t : Clock D ⊗[F] S) (r : R) : D.get r (e t) = val D t r := by
  have key : D.get r ∘ₗ (Reached D).subtype ∘ₗ e.toLinearMap = LinearMap.proj r ∘ₗ val D := by
    apply TensorProduct.ext'
    rintro ⟨f, hf⟩ u
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨s, rfl⟩ := h
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply, LinearMap.proj_apply]
      rw [he, D.meet, val_tmul]; rfl
    | zero => rw [show (⟨0, _⟩ : Clock D) = 0 from rfl]; simp
    | add f g hf hg a b => rw [show (⟨f + g, _⟩ : Clock D) = ⟨f, hf⟩ + ⟨g, hg⟩ from rfl, TensorProduct.add_tmul, map_add, map_add, a, b]
    | smul c f hf a => rw [show (⟨c • f, _⟩ : Clock D) = c • ⟨f, hf⟩ from rfl, ← TensorProduct.smul_tmul', map_smul, map_smul, a]
  exact LinearMap.congr_fun key t

/-- The rest does not change: at all readings it is in one and the same state, up to a number. -/
def Still (D : Dial F R J S) (Ψ : J) : Prop := ∃ u : S, ∀ r, ∃ a : F, D.get r Ψ = a • u

/-- **No change without entanglement, and no entanglement without change.** The rest is still if and only if the state of the universe is the product of one state of the clock and one state of the rest. -/
theorem still_iff (e : (Clock D ⊗[F] S) ≃ₗ[F] Reached D) (he : ∀ s u, (e (⟨ket D s, ket_mem D s⟩ ⊗ₜ u) : J) = D.put s u) (Ψ : Reached D) : Still D Ψ ↔ ∃ (f : Clock D) (u : S), Ψ = e (f ⊗ₜ u) := by
  constructor
  · rintro ⟨u, h⟩
    choose a ha using h
    by_cases u0 : u = 0
    · refine ⟨0, 0, ?_⟩
      have : val D (e.symm Ψ) = 0 := by funext r; rw [← get_val e he, e.apply_symm_apply, ha, u0, smul_zero]; rfl
      have := val_injective D (this.trans (map_zero _).symm)
      rw [zero_tmul, map_zero, ← e.apply_symm_apply Ψ, this, map_zero]
    · obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.toSpanSingleton F S u) (LinearMap.ker_toSpanSingleton F S u0)
      have l1 : l u = 1 := by simpa using LinearMap.congr_fun hl 1
      have mem : ∀ t : Clock D ⊗[F] S, (fun r => l (val D t r)) ∈ Clock D := fun t => by
        induction t with
        | zero => simp only [map_zero, Pi.zero_apply]; exact Submodule.zero_mem _
        | add a b ha hb => simp only [map_add, Pi.add_apply]; exact Submodule.add_mem _ ha hb
        | tmul f u =>
          have : (fun r => l (val D (f ⊗ₜ u) r)) = l u • f.1 := by funext r; rw [val_tmul, map_smul]; simp [mul_comm]
          rw [this]; exact Submodule.smul_mem _ _ f.2
      have ea : ∀ r, val D (e.symm Ψ) r = a r • u := fun r => by rw [← get_val e he, e.apply_symm_apply, ha]
      have ma := mem (e.symm Ψ)
      simp only [ea, map_smul, l1, smul_eq_mul, mul_one] at ma
      refine ⟨⟨_, ma⟩, u, e.symm.injective (val_injective D ?_)⟩
      rw [e.symm_apply_apply]
      funext r
      rw [ea, val_tmul]
  · rintro ⟨f, u, rfl⟩
    exact ⟨u, fun r => ⟨f.1 r, by rw [get_val e he, val_tmul]⟩⟩

/-- **This is a fact.** Two divisions in which the clock asks the same linked questions agree on whether the rest changes. -/
theorem fact (h : Agree D D') (all : ∀ r r', D.Linked r r') [Nonempty R] (Ψ : J) : Still D Ψ ↔ Still D' Ψ := by
  obtain ⟨U, z, z0, e⟩ := one_division h all
  constructor
  · rintro ⟨u, k⟩
    refine ⟨U u, fun r => ?_⟩
    obtain ⟨a, ha⟩ := k r
    exact ⟨z r * a, by rw [e, ha, map_smul, smul_smul]⟩
  · rintro ⟨u, k⟩
    refine ⟨U.symm u, fun r => ?_⟩
    obtain ⟨a, ha⟩ := k r
    refine ⟨(z r)⁻¹ * a, U.injective ?_⟩
    rw [e] at ha
    rw [map_smul, U.apply_symm_apply, mul_smul, ← ha, smul_smul, inv_mul_cancel₀ (z0 r), one_smul]

#print axioms get_val
#print axioms still_iff
#print axioms fact
end Woven
