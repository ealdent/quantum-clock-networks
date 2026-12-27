import Formal.ClockPortReadBranch

/-!
All tests at the same cost can use the same three dates. Every additional calibration step uses only the first two dates.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortRead
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddFlip (qubit binary weights vector)
open ShellSign (Allowed)
open ToneRead (spin)
open PortPoly (Lab Wins Witness overlap skew)
open scoped Matrix ComplexConjugate Real
open BinarySign (mat)
open Filter Topology
variable {p t a u v : ℝ} {I Z : Type} [Fintype I] [Fintype Z]
variable {d : I → ℝ} {W : Mat Lab} {T : Operator Z} {H : Mat Z}
variable {M : Operator (I → Lab)} {k n : ℕ}
open OddProbe (slots)
open BatchRead (Layout size)
open Polynomial
variable {P : ℝ[X]}
variable {f g : ℝ → ℝ}

def layout (t : ℝ) : ℕ → Layout
  | 0 => ⟨Fin 3,inferInstance,slots t⟩
  | k+1 => ⟨Fin 2 ⊕ (layout t k).Ports,inferInstance,extend t (layout t k).date⟩

theorem count (t : ℝ) (k : ℕ) : size (layout t k) = 2*k+3 := by
  induction k with
  | zero =>
    change Fintype.card (Fin 3) = _
    rw [Fintype.card_fin]
  | succ k ih =>
    change Fintype.card (Fin 2 ⊕ (layout t k).Ports) = _
    rw [Fintype.card_sum,Fintype.card_fin]
    unfold BatchRead.size at ih
    omega

theorem locations (t : ℝ) (k : ℕ) : BatchRead.OnGrid (layout t k) {t} := by
  intro i
  refine ⟨t,rfl,?_⟩
  induction k with
  | zero => exact ⟨i,rfl⟩
  | succ k ih =>
    change Fin 2 ⊕ (layout t k).Ports at i
    cases i with
    | inl j =>
      fin_cases j
      · exact ⟨0,rfl⟩
      exact ⟨1,rfl⟩
    | inr j => exact ih j

theorem linear (h : t ∈ Set.Ioo (0:ℝ) π) (k : ℕ) (a : ℝ) :
    Available (layout t k).date (fun p => skew p * a) := by
  induction k with
  | zero => exact three h a
  | succ k ih =>
    have r := branch t _ ih ih
    simp only [sub_self,mul_zero,zero_add] at r
    exact r

end ClockNetwork.PortRead
