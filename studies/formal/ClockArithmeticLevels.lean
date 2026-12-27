import Formal.ClockArithmeticPlace

/-!
Lift every energy at once. The injectivity and root relations from
the real spectrum survive in the ring of integers.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

open Spectrum
open scoped NumberField

theorem all_integral (j : Fin 28) : IsIntegral ℤ (levels j) := by
  have aux (x : ℝ) (c : Candidate x) : IsIntegral ℤ x := by
    rcases c with rfl|rfl|rfl|rfl|rfl|h|h|h|h|h|h
    · exact isIntegral_zero
    · exact isIntegral_one
    · simpa using (isIntegral_algebraMap (R:=ℤ) (A:=ℝ) (x:=2))
    · simpa using (isIntegral_algebraMap (R:=ℤ) (A:=ℝ) (x:=3))
    · simpa using (isIntegral_algebraMap (R:=ℤ) (A:=ℝ) (x:=4))
    · exact integral (i:=0) h
    · exact integral (i:=1) h
    · exact integral (i:=2) h
    · exact integral (i:=3) h
    · exact integral (i:=4) h
    · exact integral (i:=5) h
  exact aux _ ((indexed _).mpr ⟨j,rfl⟩)

theorem all_levels :
    ∃ (L : FieldChoice) (v : 𝓞 L.toIntermediateField →+* ℂ) (y : Fin 28 → 𝓞 L.toIntermediateField),
      Function.Injective v ∧ ∀ i, v (y i) = (levels i:ℂ) :=
  place (fun i => (levels i:ℂ)) fun i =>
    (all_integral i).map Complex.ofRealHom.toIntAlgHom

variable {S : Type} [CommRing S] {n : ℕ} {i : Fin 6}
variable (v : S →+* ℂ) (y : Fin 28 → S)
variable (inj : Function.Injective v) (image : ∀ i, v (y i) = (levels i:ℂ))

def family (idx : Fin n → Fin 28) (m : Function.Injective idx)
    (e : ∀ j, poly (levels (idx j)) i = 0) : Family S i n where
  y := y ∘ idx
  inj := by
    intro j k a
    apply m
    apply ordered.injective
    apply Complex.ofReal_injective
    rw [← image,← image]
    exact congrArg v a
  root := by
    intro j
    apply inj
    simp only [natural,Function.comp_apply,image,map_zero]
    have h := congrArg Complex.ofRealHom (e j)
    rw [natural,map_zero] at h
    exact h

end ClockNetwork.Arithmetic
