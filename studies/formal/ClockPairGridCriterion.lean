import Formal.ClockPairGridTest

/-!
The discrete pair comparisons are sufficient on every fine grid, so the optimal radius can be determined with integers alone.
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


theorem weak (h : Distinct v) (b : Fits v R) (u : 4*R < D) : Weak (GridRadius.code D v) := by
  intro i j k l a c e
  rcases lt_or_gt_of_ne a with p|p <;> rcases lt_or_gt_of_ne c with q|q
  · exact ordered h b u p q e
  · rw [pair_comm k]
    exact ordered h b u p q (e.trans (add_comm _ _))
  · rw [pair_comm i]
    exact ordered h b u p q ((add_comm _ _).trans e)
  rw [pair_comm i,pair_comm k]
  exact ordered h b u p q ((add_comm _ _).trans (e.trans (add_comm _ _)))

theorem hide (h : 2 < d) (e : Ends v) (b : Fits v R) (a : Distinct v) :
    Hidden v 2 := by
  let D := 4*R+1
  have t : 4*R < D := Nat.lt_succ_self _
  have l : 0 < D := by omega
  have g := GridRadius.ladder (by omega : 0 < d) e b (D:=D) (by omega)
    (η:=(R:ℝ)+1) (by
      have s : (1:ℝ) ≤ D := by exact_mod_cast l
      nlinarith)
  exact GridRadius.hide (by decide) h g ((TwoRead.three h g).mpr (weak a b t))

theorem test (h : 2 < d) :
    Feasible d 2 R ↔ ∃ v : Fin d → ℤ, Ends v ∧ Fits v R ∧ Distinct v := by
  constructor
  · rintro ⟨v,e,b,a⟩
    exact ⟨v,e,b,distinct h e b a⟩
  rintro ⟨v,e,b,a⟩
  exact ⟨v,e,b,hide h e b a⟩

end ClockNetwork.PairGrid
