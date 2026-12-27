import Formal.ClockDensitySupport

/-!
The two phases used to switch off the lamp act on complete bands.
The other three occupied bands, including the phase reference at
index 24, retain their original complex amplitudes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Density
open Readout Resonance Register Offset Apparatus Grouped

open Storage Spectrum HiddenBit Stationary Selection
variable {X : Type} [Fintype X]
variable {F K P : Operator X} {e a b t : ℝ}
variable (D : HiddenBit.Block F K P e) (B : Bands K levels) (s : SymmetricOp K)

def mask (α β : ℂ) (i : Fin 28) : ℂ :=
  if i=2 then α else if i=8 then β else 1

theorem mask_unit {α β : ℂ} (h : Complex.normSq α = 1) (k : Complex.normSq β = 1)
    (i : Fin 28) : ‖mask α β i‖ = 1 := by
  unfold mask
  split_ifs <;> simp [Complex.norm_def,h,k]

include s

theorem other (α β : ℂ) (i : Fin 28) :
    B.part i (D.other α β) = mask α β i • B.part i D.bright := by
  have j : D.component r2.value = B.part 2 D.bright :=
    (component D B s 2 r2.zero HiddenBit.first.1.ne').symm
  have l : D.component r8.value = B.part 8 D.bright :=
    (component D B s 8 r8.zero HiddenBit.second.1.ne).symm
  rw [HiddenBit.Block.other,j,l,turn,turn,map_add,map_add,map_smul,map_smul,
    B.split s,B.split s,mask]
  by_cases g : i=2
  · subst i
    simp [sub_smul]
  by_cases q : i=8
  · subst i
    simp [sub_smul]
  simp [g,q]

end ClockNetwork.Density
