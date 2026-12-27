import Formal.ClockLotSignPad

/-!
Any list of at most twice the number of sign changes admits a cheaper lottery. Seven hidden step values are both necessary and sufficient to force the full cost on the alternating quartet.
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

theorem saving (s : S ⊆ Set.Icc (0:ℝ) 1) (u : T.Finite) (v : T ⊆ Set.Ioo (0:ℝ) π)
    (h : T.ncard ≤ 2*i+2)
    (r : PortRead.SignTest S (2*k+4)) : Physical S T (2*(k+i)+3) := by
  have j := PortSet.necessary s r
  obtain ⟨P,w,y⟩ := r
  obtain ⟨f,a,l⟩ := bounded u v h w
  apply sufficient s v
  refine ⟨by omega,f,by rwa [Nat.add_sub_cancel],fun p c t b => ?_⟩
  rw [l t b p]
  have z : 0 < PortPoly.overlap p := mul_pos (j p c).1 (sub_pos.mpr (j p c).2.1)
  exact mul_pos (mul_pos (pow_pos z _) (pow_pos (PortRead.gains (v b)).1 _)) (y _ c)

theorem finite {x : ℝ} {l : List ℝ} (d : PortCut.Ordered (x::l))
    (u : T.Finite) (v : T ⊆ Set.Ioo (0:ℝ) π) (h : T.ncard ≤ 2*i+2) :
    Physical (PortCut.candidates (x::l)) T (2*(PortCut.changes x l+i)+3) :=
  saving (fun p r => PortCut.inside (d.1 p r)) u v h
    ((PortCut.sign_count d _).mpr (by omega))

theorem quartet (u : T.Finite) (v : T ⊆ Set.Ioo (0:ℝ) π) (h : T.ncard ≤ 2*i+2) :
    Physical SevenSteps.family T (2*i+9) := by
  rw [show 2*i+9 = 2*(3+i)+3 by omega]
  apply saving SevenSteps.valid u v h
  have d : PortCut.Ordered [1/10,4/5,3/10,3/5] := by
    norm_num [PortCut.Ordered,PortCut.Active,PortCut.minor,min_def,List.pairwise_cons]
  exact (PortCut.sign_count d 10).mpr (by norm_num [PortCut.changes,PortCut.side])

theorem six (u : T.Finite) (v : T ⊆ Set.Ioo (0:ℝ) π) (h : T.ncard ≤ 6) :
    Physical SevenSteps.family T 13 := quartet (i:=2) u v h

theorem threshold {δ : ℝ} (u : δ ∈ Set.Ioc (0:ℝ) (1/64)) :
    (SevenSteps.steps δ).ncard = 7 ∧
    (∀ n, (Reads SevenSteps.family (SevenSteps.steps δ) n ↔ 15 ≤ n) ∧
      (Physical SevenSteps.family (SevenSteps.steps δ) n ↔ 15 ≤ n)) ∧
    ∀ T : Set ℝ, T.Finite → T ⊆ Set.Ioo (0:ℝ) π → T.ncard ≤ 6 →
      Physical SevenSteps.family T 13 := by
  refine ⟨?_,LotFrame.seven u,fun _ => six⟩
  have c : (SevenSteps.steps δ).Finite := Set.finite_range _
  have k : (SevenSteps.steps δ).ncard ≤ 7 := by
    simpa [SevenSteps.steps] using
      Set.ncard_image_le (s:=Set.univ) (f:=SevenSteps.gap δ)
  by_contra! z
  have r := (LotFrame.seven u 13).2.mp (six c (SevenSteps.short u) (by omega))
  omega

end ClockNetwork.LotSign
