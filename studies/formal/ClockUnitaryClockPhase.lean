import Formal.ClockSignWindowUnitary
import Formal.ClockBandClockRoot

/-!
A finite matrix always misses a phase on the circle. Pigeonhole a set of distinct roots of unity against its finite spectrum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V A B H K D : Mat X} {z : ℂ} {x y : X → ℂ}
variable {n i j : ℕ}

theorem regular (U : Mat X) :
    ∃ z : ℂ, Complex.normSq z = 1 ∧ IsUnit (z • (1:Mat X) - U) := by
  let S := spectrum ℂ U
  letI : Fintype S := U.finite_spectrum.fintype
  let d := Fintype.card S
  have e : ∃ i : Fin (d+1), BandClock.node i ∉ S := by
    by_contra! h
    let a : Fin (d+1) → S := fun i => ⟨_,h i⟩
    have p : Function.Injective a := fun _ _ e => BandClock.injective (congrArg Subtype.val e)
    have q := Fintype.card_le_of_injective a p
    rw [Fintype.card_fin] at q
    exact (Nat.not_succ_le_self d) q
  obtain ⟨i,p⟩ := e
  refine ⟨BandClock.node i,?_,?_⟩
  · exact (show Complex.normSq (BandClock.node i) = 1 by
      rw [Complex.normSq_eq_norm_sq,BandClock.unit,one_pow])
  rw [← Algebra.algebraMap_eq_smul_one]
  exact spectrum.notMem_iff.mp p

theorem inverse (p : IsUnit A) : ∃ B, A*B=1 ∧ B*A=1 := by
  obtain ⟨v,rfl⟩ := p
  exact ⟨↑v⁻¹,v.val_inv,v.inv_val⟩

end ClockNetwork.UnitaryClock
