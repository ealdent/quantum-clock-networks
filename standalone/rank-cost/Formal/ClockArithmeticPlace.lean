import Formal.ClockArithmeticIntegral
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
Put a finite set of algebraic integers inside one Galois extension.
Its given embedding into the complex numbers preserves all relations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

open scoped NumberField
open NumberField
abbrev FieldChoice := FiniteGaloisIntermediateField ℚ (algebraicClosure ℚ ℂ)

theorem place {I : Type} [Finite I] (x : I → ℂ) (h : ∀ i, IsIntegral ℤ (x i)) :
    ∃ (L : FieldChoice) (v : 𝓞 L.toIntermediateField →+* ℂ) (y : I → 𝓞 L.toIntermediateField),
      Function.Injective v ∧ ∀ i, v (y i) = x i := by
  let A := algebraicClosure ℚ ℂ
  let w : I → A := fun i => ⟨x i,mem_algebraicClosure_iff'.mpr (h i).tower_top⟩
  let L := FiniteGaloisIntermediateField.adjoin ℚ (Set.range w)
  let E := L.toIntermediateField
  let b : E →+* ℂ := A.val.toRingHom.comp E.val.toRingHom
  let a : I → E := fun i => ⟨w i,FiniteGaloisIntermediateField.subset_adjoin ℚ
    (Set.range w) (Set.mem_range_self i)⟩
  have eq : ∀ i, b (a i) = x i := fun _ => rfl
  have z : ∀ i, IsIntegral ℤ (a i) := fun i =>
    (isIntegral_algHom_iff b.toIntAlgHom b.injective).mp (show IsIntegral ℤ (b (a i)) by
      rw [eq];exact h i)
  let v := b.comp (algebraMap (𝓞 E) E)
  exact ⟨L,v,fun i => ⟨a i,z i⟩,b.injective.comp RingOfIntegers.coe_injective,eq⟩

end ClockNetwork.Arithmetic
