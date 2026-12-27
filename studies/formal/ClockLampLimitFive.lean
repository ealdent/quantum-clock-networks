import Formal.ClockLampLimitResidues

/-!
Project onto the five occupied bands. Their action on the
completion light is scalar along the starting word. All other
bands vanish, including any unoccupied degeneracy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampLimit
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum HiddenBit Arithmetic
open scoped ComplexConjugate
open Stationary Storage Selection
variable {X : Type} [Fintype X] {F K P : Operator X} {e : ℝ}
variable (D : HiddenBit.Block F K P e) (B : Bands K levels) (s : SymmetricOp K)

abbrev five := levels ∘ idx2

def mass (i : Fin 5) := HiddenBit.fraction (five i)

def amplitudes (α β : ℂ) (i : Fin 5) := Density.mask α β (idx2 i) * (mass i:ℂ)

theorem injective : Function.Injective idx2 := by
  unfold Function.Injective
  decide

theorem roots (i : Fin 5) : p2 (five i) = 0 ∧ HiddenBit.slope (five i) ≠ 0 := by
  fin_cases i
  · exact ⟨r2.zero,residue2.1⟩
  · exact ⟨r8.zero,residue8.1⟩
  · exact ⟨r13.zero,residue13.1⟩
  · exact ⟨r18.zero,residue18.1⟩
  · exact ⟨r24.zero,residue24.1⟩

include s
theorem vanish {j : Fin 28} (g : j ∉ Set.range idx2) :
    B.part j (Density.startWord D) = 0 := by
  by_contra d
  rcases Density.present D B s j d with rfl|⟨i,rfl⟩
  · exact g ⟨4,rfl⟩
  fin_cases i
  · exact g ⟨0,rfl⟩
  · exact g ⟨1,rfl⟩
  · exact g ⟨2,rfl⟩
  exact g ⟨3,rfl⟩

theorem coefficient (α β : ℂ) (i : Fin 5) :
    P (B.part (idx2 i) (Density.desired D α β)) =
      amplitudes α β i • Density.startWord D := by
  rw [Density.points D B s, Density.startWord,Challenge.unit,map_smul,map_smul,map_smul,
    Density.component D B s _ (roots i).1 (roots i).2,D.response_at,
    smul_comm (Challenge.amplitude _),amplitudes,mul_smul]
  rfl

end ClockNetwork.LampLimit
