import Formal.ClockShellSignInteger

/-!
All uniform cutoffs hold inside stationary correlations with arbitrary energy-preserving common frames and unknown real start. Both observation costs are separately sharp.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ShellSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open FrameShell (Iso Shell)
open UnitaryClock (Model embed drive)
open scoped ComplexConjugate Matrix
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {U V : Mat X} {x : X → ℂ} {E : Matrix Y X ℂ} {L : Y → ℝ} {r : ℝ}
variable {f g : I → X → ℂ} {p : Equiv.Perm I} {d m : ℕ}
variable {M : Operator (I → Y)} {W : Mat Y} {H : Y → ℝ}
open UnitaryClock (localLaw total)
variable {C : Model U} {a b : I → ℝ}
open SignWindow (sectionOf Direction)
variable {j : I → ℕ}

theorem short (u : BasisChange U) (C : Model U) (e : dot x x = 1)
    (b : Fintype.card X ≤ d) (q : 2 ≤ d) (h : sign C x j) :
    ∃ s : Finset (Fin (2*d-1)), s.card ≤ d+1 ∧ sign C x (fun i : s => i.val.val) := by
  obtain ⟨s,p,l⟩ := RayBasis.any_dates (SignWindow.clock u e) (SignWindow.opposite u e)
    b q j ((discrete C e _).mp h)
  exact ⟨s,p,(discrete C e _).mpr l⟩

theorem latest (d : ℕ) (q : 2 ≤ d) :
    ∃ (X : Type) (_ : Fintype X) (U : Mat X) (x : X → ℂ) (C : Model U),
      Fintype.card X = d ∧ BasisChange U ∧ dot x x = 1 ∧
      ∀ m, window C x m ↔ 2*d-1 ≤ m := by
  obtain ⟨X,inst,U,x,p,u,e,w⟩ := LateSign.sharp d q
  obtain ⟨C⟩ := UnitaryClock.realize u
  exact ⟨X,inst,U,x,C,p,u,e,fun m => (integer C e m).trans (w m)⟩

theorem adjacent (d : ℕ) (q : 2 ≤ d) :
    ∃ (X : Type) (_ : Fintype X) (U : Mat X) (x : X → ℂ) (C : Model U),
      Fintype.card X = d ∧ BasisChange U ∧ dot x x = 1 ∧
      SignWindow.lag (SignWindow.run U x) 1 ≠ 0 ∧
      ∀ m, window C x m ↔ d+1 ≤ m := by
  obtain ⟨X,inst,U,x,p,u,e,n,w,_⟩ := NearSign.sharp d q
  obtain ⟨C⟩ := UnitaryClock.realize u
  exact ⟨X,inst,U,x,C,p,u,e,n 0 (by omega) 1 (by omega),fun m => (integer C e m).trans (w m)⟩

theorem all_positions (d : ℕ) (q : 2 ≤ d) :
    ∃ (U : Mat (Fin d)) (x : Fin d → ℂ) (C : Model U),
      BasisChange U ∧ dot x x = 1 ∧
      ∀ (I : Type) [Fintype I] (j : I → ℕ), sign C x j ↔
        Function.Surjective (FullPeriod.residue d ∘ j) := by
  obtain ⟨U,x,u,e,w⟩ := FullPeriod.every_position d q
  obtain ⟨C⟩ := UnitaryClock.realize u
  exact ⟨U,x,C,u,e,fun I _ j => (discrete C e j).trans (w.1 I j)⟩

end ClockNetwork.ShellSign
