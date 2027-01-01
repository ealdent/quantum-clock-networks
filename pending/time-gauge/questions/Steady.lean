import Woven

/- The rest obeys the same law at all times if and only if the universe has a symmetry that moves the clock. So the symmetry is not an extra assumption. It says that there is a law. -/
namespace Steady
open Overlap Division Factor Woven TensorProduct

variable {F R J S : Type*} [Field F] [AddCommGroup J] [Module F J] [AddCommGroup S] [Module F S] {D : Dial F R J S}

/-- Moving the readings by `φ`, with the overlaps unchanged, moves the states of the clock. -/
def turn (φ : R ≃ R) : (R → F) ≃ₗ[F] R → F where
  toFun f r := f (φ.symm r)
  invFun f r := f (φ r)
  map_add' f g := rfl
  map_smul' a f := rfl
  left_inv f := by funext r; simp
  right_inv f := by funext r; simp

theorem turn_ket (φ : R ≃ R) (cov : ∀ r s, D.ov (φ r) (φ s) = D.ov r s) (s : R) : turn φ (ket D s) = ket D (φ s) := by
  funext r
  have := cov (φ.symm r) s
  rw [φ.apply_symm_apply] at this
  exact this.symm

theorem turn_clock (φ : R ≃ R) (cov : ∀ r s, D.ov (φ r) (φ s) = D.ov r s) : (Clock D).map (turn φ).toLinearMap = Clock D := by
  unfold Clock
  rw [Submodule.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨φ s, (turn_ket φ cov s).symm⟩
  · rintro ⟨s, rfl⟩; exact ⟨ket D (φ.symm s), ⟨_, rfl⟩, by have := turn_ket φ cov (φ.symm s); rwa [φ.apply_symm_apply] at this⟩

/-- **A law is a symmetry.** Let `P` be the states that the universe can be in, and let the overlaps not change when all readings are moved by `φ`. Then the rest goes from every reading `r` to the reading
    `φ r` by one and the same map, for every state in `P`, if and only if there is a change `V` of the universe that takes the question `r` to the question `φ r` and leaves every state in `P` as it is. -/
theorem law_iff (e : (Clock D ⊗[F] S) ≃ₗ[F] Reached D) (he : ∀ s u, (e (⟨ket D s, ket_mem D s⟩ ⊗ₜ u) : J) = D.put s u) (φ : R ≃ R) (cov : ∀ r s, D.ov (φ r) (φ s) = D.ov r s) (P : Set (Reached D)) :
    (∃ w : S ≃ₗ[F] S, ∀ Ψ ∈ P, ∀ r, D.get (φ r) Ψ = w (D.get r Ψ)) ↔
      ∃ (V : Reached D ≃ₗ[F] Reached D) (w : S ≃ₗ[F] S), (∀ r Ψ, D.get (φ r) (V Ψ) = w (D.get r Ψ)) ∧ (∀ s u, (V ⟨D.put s u, put_mem D s u⟩ : J) = D.put (φ s) (w u)) ∧ ∀ Ψ ∈ P, V Ψ = Ψ := by
  constructor
  · rintro ⟨w, h⟩
    let v : Clock D ≃ₗ[F] Clock D := (turn φ).submoduleMap (Clock D) |>.trans (LinearEquiv.ofEq _ _ (turn_clock φ cov))
    have vk : ∀ s, v ⟨ket D s, ket_mem D s⟩ = ⟨ket D (φ s), ket_mem D _⟩ := fun s => Subtype.ext (turn_ket φ cov s)
    have vv : ∀ (f : Clock D) r, (v f).1 (φ r) = f.1 r := fun f r => congrArg f.1 (φ.symm_apply_apply r)
    let V := e.symm.trans ((TensorProduct.congr v w).trans e)
    have hV : ∀ t, V (e t) = e (TensorProduct.congr v w t) := fun t => by simp [V]
    have g : ∀ r Ψ, D.get (φ r) (V Ψ) = w (D.get r Ψ) := fun r Ψ => by
      obtain ⟨t, rfl⟩ := e.surjective Ψ
      rw [hV, get_val e he, get_val e he]
      induction t with
      | zero => simp
      | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
      | tmul f u => rw [TensorProduct.congr_tmul, val_tmul, val_tmul, vv, map_smul]
    refine ⟨V, w, g, fun s u => ?_, fun Ψ hΨ => ?_⟩
    · have : (⟨D.put s u, put_mem D s u⟩ : Reached D) = e (⟨ket D s, ket_mem D s⟩ ⊗ₜ u) := Subtype.ext (he s u).symm
      rw [this, hV, TensorProduct.congr_tmul, vk, he]
    · apply e.symm.injective
      apply val_injective D
      funext r
      rw [← get_val e he, ← get_val e he, e.apply_symm_apply, e.apply_symm_apply, ← φ.apply_symm_apply r, g, h Ψ hΨ]
  · rintro ⟨V, w, g, -, fix⟩
    exact ⟨w, fun Ψ hΨ r => by rw [← g, fix Ψ hΨ]⟩

#print axioms turn_clock
#print axioms law_iff
end Steady
