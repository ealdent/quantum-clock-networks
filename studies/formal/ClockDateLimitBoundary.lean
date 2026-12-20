import Formal.ClockDateLimitMinimum

/-!
In dimension two the initial three dates exhaust the window. In dimension three an improvement with distinct dates uses every date. Larger dimensions already permit a proper subset.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateLimit
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open FrameShell (Iso Shell pull)
open ShellSign (Allowed record dates outcome)
open UnitaryClock (Model total)
open SignWindow (Orbit)
open LastWindow (Witness Delayed)
open FourDates (center prediction Inside Covers)
open scoped ComplexConjugate Matrix
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {U V : Mat X} {x : X → ℂ} {E : Matrix Y X ℂ}
variable {F G : I → X → ℂ} {f g : ℕ → X → ℂ} {H L : Y → ℝ}
variable {n m d t i j k s : ℕ} {v o : ℝ}
local instance (priority := 2000) (m : ℕ) : DecidableEq (Fin m) :=
  fun i j => Classical.propDecidable (i=j)
variable {r : Fin m → ℕ} {C : Model U}

theorem capacity (h : Schedule r s t) : m ≤ 2*t+1 := by
  let a : Fin m → Fin (2*t+1) := fun i => ⟨r i-s,by have := (h.2 i).2; omega⟩
  have b : Function.Injective a := by
    intro i j q
    have l : r i - s = r j - s := congrArg Fin.val q
    have k := (h.2 i).1
    have y := (h.2 j).1
    exact h.1 (by omega)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective a b

theorem range (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d) (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m)
    (h : Improves C x (d-1) m) : 5 ≤ m ∧ m ≤ 2*d-1 := by
  refine ⟨necessary u e C d₀ p q h,?_⟩
  obtain ⟨_,_,y,_⟩ := h
  have := capacity y
  omega

theorem possible (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d) (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m) :
    (∃ m, Improves C x (d-1) m) ↔ 3 ≤ d := by
  constructor
  · rintro ⟨m,y⟩
    have := range u e C d₀ p q y
    omega
  exact fun b => ⟨_,sufficient u e C d₀ b q⟩

theorem subset (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d) (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m) :
    (∃ m, m < 2*d-1 ∧ Improves C x (d-1) m) ↔ 4 ≤ d := by
  constructor
  · rintro ⟨m,k,y⟩
    have := necessary u e C d₀ p q y
    omega
  exact fun _ => ⟨5,by omega,sufficient u e C d₀ (by omega) q⟩

end ClockNetwork.DateLimit
