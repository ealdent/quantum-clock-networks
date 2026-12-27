import Formal.ClockPairGridObstruction

/-!
The search covers all small signed integer patterns. At eight levels and rank two the smallest radius is exactly two grid points.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PairGrid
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


theorem digit {v : Fin 8 → ℤ} (b : Fits v R) (p : R < 2) (i : Fin 8) :
    ∃ a : Fin 3, val a = v i := by
  have g := abs_le.mp (b i)
  refine ⟨⟨(v i+1).toNat,by omega⟩,?_⟩
  simp only [val]
  omega

theorem lower (g : Feasible 8 2 R) : 2 ≤ R := by
  by_contra! p
  obtain ⟨v,y,b,a⟩ := (test (by decide : 2 < 8)).mp g
  choose w h using digit b p
  have e : small (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) = v := by
    funext i
    fin_cases i
    · exact (y 0 (by decide)).symm
    · exact h 1
    · exact h 2
    · exact h 3
    · exact h 4
    · exact h 5
    · exact h 6
    exact (y 7 (by decide)).symm
  exact obstruction _ _ _ _ _ _ (e.symm ▸ necessary a)

theorem best : Best 8 2 2 := ⟨upper,fun _ => lower⟩

theorem exact (b : η ∈ Set.Ioc 0 (1/4)) :
    Least 8 2 η (⌊(2:ℝ)/η⌋₊+1) := by
  have p := GridRadius.formula (by decide) (by decide) best b.1 (by
    push_cast
    linarith only [b.2])
  norm_num [GridRadius.least] at p
  exact p

theorem hundred_one : Least 8 2 (1/50) 101 := by
  have t := exact (by norm_num : (1:ℝ)/50 ∈ Set.Ioc 0 (1/4))
  norm_num at t
  exact t

end ClockNetwork.PairGrid
