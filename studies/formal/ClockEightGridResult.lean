import Formal.ClockEightGridExclude

/-!
All spacings and all positive tolerances for the eight-level rank-two Fourier mixture. The boundary is strict at every jump.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EightGrid
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open GridRadius (Best Hidden Fits Ends Feasible)
open CompactGrid (Supports Least)
open TwoRead (Weak)
variable {v : Fin d → ℤ} {R D : ℕ}

open FiniteLadder (OnGrid)
open GridRadius (code)


theorem criterion :
    Supports 8 2 η D ↔ (D = 4 ∧ 3 < 4*η) ∨ (5 ≤ D ∧ 2 < D*η) := by
  constructor
  · intro t
    have m := PairSpan.four t
    rcases eq_or_lt_of_le m with e|e
    · subst D
      exact .inl ⟨rfl,coarse_needed t⟩
    exact .inr ⟨e,by simpa using GridRadius.necessary (by decide) (by decide) PairGrid.best t⟩
  rintro (⟨rfl,t⟩|⟨p,t⟩)
  · exact four t
  exact higher p t

def minimum (η : ℝ) : ℕ :=
  if 3/4 < η then 4 else max 5 (GridRadius.least 2 η)

theorem cutoff (p : 0 < η) : Supports 8 2 η D ↔ minimum η ≤ D := by
  rw [criterion, minimum]
  split
  · rename_i h
    constructor
    · rintro (⟨t,_⟩|⟨b,_⟩) <;> omega
    intro a
    rcases eq_or_lt_of_le a with e|e
    · exact .inl ⟨e.symm,by linarith⟩
    have m : (5:ℝ) ≤ D := by exact_mod_cast (show 5 ≤ D from e)
    exact .inr ⟨e,by nlinarith⟩
  rename_i h
  have a : ¬3 < 4*η := by linarith
  have b : (2:ℝ) < D*η ↔ GridRadius.least 2 η ≤ D := by
    simpa using (GridRadius.rounding (R:=2) (D:=D) p)
  simp only [a,and_false,false_or,b,max_le_iff]

theorem optimum (p : 0 < η) : Least 8 2 η (minimum η) :=
  ⟨(cutoff p).mpr le_rfl,fun _ => (cutoff p).mp⟩

theorem boundary : Least 8 2 (3/4) 5 ∧ Least 8 2 (2/5) 6 := by
  constructor
  · have t := optimum (by norm_num : (0:ℝ) < 3/4)
    norm_num [minimum,GridRadius.least] at t
    rw [show ⌊(8:ℝ)/3⌋₊ = 2 from (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)] at t
    exact t
  have t := optimum (by norm_num : (0:ℝ) < 2/5)
  norm_num [minimum,GridRadius.least] at t
  exact t

end ClockNetwork.EightGrid
