import Formal.ClockArithmeticBlocks
import Formal.ClockArithmeticEliminate

/-!
Apply the residue tests in the shared number field and transport
a real linear relation through its fixed complex embedding.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

open Spectrum
open scoped NumberField

theorem over_real
    (c0 : Fin 3 → ℤ) (c1 : Fin 3 → ℤ) (c2 : Fin 5 → ℤ)
    (c3 : Fin 5 → ℤ) (c4 : Fin 4 → ℤ) (c5 : Fin 3 → ℤ)
    (z0 : ∑ j, c0 j = 0) (z1 : ∑ j, c1 j = 0) (z2 : ∑ j, c2 j = 0)
    (z3 : ∑ j, c3 j = 0) (z4 : ∑ j, c4 j = 0) (z5 : ∑ j, c5 j = 0)
    (q : ℤ) (e : blend (levels ∘ idx0) c0 + blend (levels ∘ idx3) c3 +
      blend (levels ∘ idx5) c5 + blend (levels ∘ idx1) c1 +
      blend (levels ∘ idx2) c2 + blend (levels ∘ idx4) c4 + (q:ℝ) = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 ∧ q = 0 := by
  obtain ⟨L,v,y,inj,image⟩ := all_levels
  let K := L.toIntermediateField
  letI : NumberField K := {}
  haveI : IsGalois ℚ K := L.isGalois
  refine eliminate (exists_frobenius K 7 (by decide)) (exists_frobenius K 11 (by decide))
    (exists_frobenius K 19 (by decide))
    (family v y inj image idx0 inj0 valid0)
    (family v y inj image idx1 inj1 valid1)
    (family v y inj image idx2 inj2 valid2)
    (family v y inj image idx3 inj3 valid3)
    (family v y inj image idx4 inj4 valid4)
    (family v y inj image idx5 inj5 valid5)
    c0 c1 c2 c3 c4 c5 z0 z1 z2 z3 z4 z5 q ?_
  apply inj
  simp only [family,map_add,blend_map,map_zero,map_intCast]
  have a : v ∘ y = Complex.ofRealHom ∘ levels := funext image
  have t := congrArg Complex.ofRealHom e
  simp only [map_add,blend_map,map_zero,map_intCast] at t
  simp only [← Function.comp_assoc,a]
  simpa only [← Function.comp_assoc] using t

end ClockNetwork.Arithmetic
