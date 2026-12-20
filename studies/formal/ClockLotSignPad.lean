import Formal.ClockLotSignInterpolate

/-!
Align the step powers in a population witness. When a monomial needs more powers of the step, insert an interpolating polynomial on its finite set of values.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LotSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Wins)
open BlindStep (Pattern Signal)
open LotFrame (Game Ticket Reads Physical Test)
open LagMoment (Terms)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real
variable {I : Type} [Fintype I] {d : I → Fin 3} {W : Mat Lab}
variable {G H : Game} {p t a u b : ℝ} {n m k i j : ℕ} {S T : Set ℝ}
variable {f g : ℝ → ℝ → ℝ}
open Polynomial
open PortPoly (Witness)
variable {P : ℝ[X]} {A : Finset ℝ}

theorem align (u : T.Finite) (v : T ⊆ Set.Ioo (0:ℝ) π) (h : T.ncard ≤ m+2)
    (a : m ≤ 2*i) (c : ℝ) : ∃ f, Terms (2*i) f ∧ ∀ t ∈ T, ∀ p,
      f p (PortRead.gain t) = c * PortPoly.overlap p^i * PortRead.gain t^m := by
  by_cases l : i ≤ m
  · exact ⟨_,.one c l a le_rfl,fun _ _ _ => rfl⟩
  obtain ⟨Q,y,j⟩ := inverse u.toFinset
    (fun t r => (PortRead.gains (v (u.mem_toFinset.mp r))).1) (i-m)
  rw [Set.ncard_eq_toFinset_card T u] at h
  refine ⟨_,(insert_power (P:=Q) (n:=i) (by omega)).smul c,fun t b p => ?_⟩
  have d := j t (u.mem_toFinset.mpr b)
  have r : PortRead.gain t^i = PortRead.gain t^m * PortRead.gain t^(i-m) := by
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [r]
  linear_combination (c * PortPoly.overlap p^i * PortRead.gain t^m) * d

theorem pad (u : T.Finite) (v : T ⊆ Set.Ioo (0:ℝ) π) (h : T.ncard ≤ m+2)
    (c : i+j = n+1) (a : m ≤ 2*i) (w : Witness (2*j+2) P) :
    ∃ f, Terms (2*n) f ∧ ∀ t ∈ T, ∀ p,
      PortPoly.skew p * f p (PortRead.gain t) =
        PortPoly.overlap p^i * PortRead.gain t^m * P.eval p := by
  induction j generalizing i P with
  | zero =>
    refine ⟨_,LagMoment.constant 0 _,fun _ _ p => ?_⟩
    rw [w.small,eval_zero,mul_zero,mul_zero]
  | succ j ih =>
    obtain ⟨b,R,g,r⟩ := (w.raise
      (show 2*(j+1)+2 ≤ 2*j+2+2 by omega)).reduce (n:=2*j+2) (by omega)
    obtain ⟨f,k,d⟩ := ih (i:=i+1) (by omega) (by omega) g
    obtain ⟨z,y,o⟩ := align u v h a b
    refine ⟨_,(y.raise (by omega)).add k,fun t l p => ?_⟩
    rw [mul_add,d t l p,o t l p,r p,pow_succ]
    ring

theorem bounded (u : T.Finite) (v : T ⊆ Set.Ioo (0:ℝ) π) (h : T.ncard ≤ 2*i+2)
    (w : Witness (2*k+4) P) : ∃ f, Terms (2*(k+i)) f ∧ ∀ t ∈ T, ∀ p,
      PortPoly.skew p * f p (PortRead.gain t) =
        PortPoly.overlap p^i * PortRead.gain t^(2*i) * P.eval p :=
  pad u v h (j:=k+1) (by omega) le_rfl (w.raise (by omega))

end ClockNetwork.LotSign
