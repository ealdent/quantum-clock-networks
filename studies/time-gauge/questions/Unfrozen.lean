import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Module

/- Different questions make different clocks. Can one of these clocks see a rest that never changes, in any state of the universe? Here only the energy operator of the universe is given, and no questions. -/
namespace Unfrozen
open TensorProduct

variable {F C S : Type*} [Field F] [AddCommGroup C] [Module F C] [AddCommGroup S] [Module F S]

/-- From a state that is not zero, a map of the rest makes a product of one state of the clock, which is not zero, and any wanted state of the rest. -/
theorem pick {t : C ⊗[F] S} (ht : t ≠ 0) : ∃ c : C, c ≠ 0 ∧ ∀ u : S, ∃ m : S →ₗ[F] S, TensorProduct.map LinearMap.id m t = c ⊗ₜ u := by
  classical
  let b := Module.Basis.ofVectorSpace F S
  let q := TensorProduct.equivFinsuppOfBasisRight (M := C) b
  obtain ⟨x, rfl⟩ := q.symm.surjective t
  have x0 : x ≠ 0 := fun e => ht (by rw [e, map_zero])
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp x0
  refine ⟨x i, by simpa using hi, fun u => ⟨(LinearMap.toSpanSingleton F S u) ∘ₗ (b.coord i), ?_⟩⟩
  rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply]
  simp only [Finsupp.sum, map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, Module.Basis.coord_apply, Module.Basis.repr_self, LinearMap.toSpanSingleton_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Finsupp.single_eq_of_ne hj.symm]
  · intro h; rw [Finsupp.notMem_support_iff.mp h, zero_tmul]

/-- **No clock sees nothing.** Let the energy operator of the universe have a level `l` that belongs to one state only, as the lowest level is in many systems. If it is the energy of a clock alone, so that the
    rest never changes in any state of the universe, then the rest has only one state. So every clock that leaves out something with more than one state sees it change in some state of the universe. -/
theorem level {h : C →ₗ[F] C} {l : F} {t : C ⊗[F] S} (ht : t ≠ 0) (at' : TensorProduct.map h LinearMap.id t = l • t) (one : ∀ x : C ⊗[F] S, TensorProduct.map h LinearMap.id x = l • x → ∃ a : F, x = a • t)
    (u v : S) (hu : u ≠ 0) : ∃ a : F, v = a • u := by
  obtain ⟨c, c0, k⟩ := pick ht
  have eig : ∀ u, ∃ a : F, c ⊗ₜ[F] u = a • t := fun u => by
    obtain ⟨m, hm⟩ := k u
    apply one
    rw [← hm, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id, ← LinearMap.map_smul, ← at', ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]
  obtain ⟨a, ha⟩ := eig u
  obtain ⟨b, hb⟩ := eig v
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.toSpanSingleton F C c) (LinearMap.ker_toSpanSingleton F C c0)
  have g1 : g c = 1 := by simpa using LinearMap.congr_fun hg 1
  let G : C ⊗[F] S →ₗ[F] S := TensorProduct.lift (LinearMap.lsmul F S ∘ₗ g)
  have Gc : ∀ u, G (c ⊗ₜ u) = u := fun u => by simp [G, g1]
  have a0 : a ≠ 0 := fun e => hu (by rw [← Gc u, ha, e, zero_smul, map_zero])
  refine ⟨b * a⁻¹, ?_⟩
  rw [← Gc v, ← Gc u, hb, ha, ← map_smul, smul_smul, mul_assoc, inv_mul_cancel₀ a0, mul_one]

/-- The same for energies without gaps. Let `P` be a part of the energy, so that it commutes with everything that commutes with the energy. Let any two such operators commute with each other on this part, which
    says that no energy in it occurs twice. If the energy is that of a clock alone, all operators on the rest commute, and the rest has only one state. -/
theorem part {h : C →ₗ[F] C} {P : C ⊗[F] S →ₗ[F] C ⊗[F] S} (P0 : P ≠ 0) (own : ∀ A : C ⊗[F] S →ₗ[F] C ⊗[F] S, A ∘ₗ TensorProduct.map h LinearMap.id = TensorProduct.map h LinearMap.id ∘ₗ A → A ∘ₗ P = P ∘ₗ A)
    (once : ∀ A B : C ⊗[F] S →ₗ[F] C ⊗[F] S, A ∘ₗ TensorProduct.map h LinearMap.id = TensorProduct.map h LinearMap.id ∘ₗ A → B ∘ₗ TensorProduct.map h LinearMap.id = TensorProduct.map h LinearMap.id ∘ₗ B →
      A ∘ₗ B ∘ₗ P = B ∘ₗ A ∘ₗ P) (a b : S →ₗ[F] S) : a ∘ₗ b = b ∘ₗ a := by
  obtain ⟨x, hx⟩ : ∃ x, P x ≠ 0 := by by_contra k; push_neg at k; exact P0 (LinearMap.ext k)
  obtain ⟨c, c0, k⟩ := pick hx
  have com : ∀ m : S →ₗ[F] S, TensorProduct.map (LinearMap.id : C →ₗ[F] C) m ∘ₗ TensorProduct.map h LinearMap.id = TensorProduct.map h LinearMap.id ∘ₗ TensorProduct.map LinearMap.id m := fun m => by
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id, LinearMap.id_comp, LinearMap.comp_id]
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.toSpanSingleton F C c) (LinearMap.ker_toSpanSingleton F C c0)
  have g1 : g c = 1 := by simpa using LinearMap.congr_fun hg 1
  let G : C ⊗[F] S →ₗ[F] S := TensorProduct.lift (LinearMap.lsmul F S ∘ₗ g)
  have Gc : ∀ u, G (c ⊗ₜ u) = u := fun u => by simp [G, g1]
  ext u
  obtain ⟨m, hm⟩ := k u
  have e := LinearMap.congr_fun (once _ _ (com a) (com b)) (TensorProduct.map LinearMap.id m x)
  have pm := LinearMap.congr_fun (own _ (com m)) x
  simp only [LinearMap.comp_apply] at e pm
  rw [← pm, hm] at e
  simp only [TensorProduct.map_tmul, LinearMap.id_apply] at e
  simpa [Gc] using congrArg G e

#print axioms pick
#print axioms level
#print axioms part
end Unfrozen
