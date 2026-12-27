import Formal.ClockOddFlipExact

/-!
A diagonal clock realizes any finite probability law in a bounded energy window, with the same stationary-pair interpretation as the general detector.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddFlip
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open ShellSign (Allowed)
open UnitaryClock (Model embed drive)
open ToneRead (spin)
open scoped ComplexConjugate Matrix
open Filter Topology
variable {X I : Type} [Fintype X] [Fintype I] {J : Type}
variable {f g : J → X → ℂ} {c : J → ℂ}
variable {U V : Mat X} {C : Model U} {x y : X → ℂ} {s t b : ℝ}
variable {p q F G : X → ℝ} {d : I → ℝ}
variable {W R : Mat (X × X)} {M₀ : Operator (I → X × X)}
variable {a u v : ℝ}

def diagonal (h : UnitaryClock.Levels F) : Model (UnitaryClock.phases F 1) where
  F := F
  V := 1
  bounded := h
  valid := UnitaryAverage.identity X
  match_step := by rw [UnitaryClock.basis,Matrix.conjTranspose_one,one_mul,mul_one]

def vector (p : X → ℝ) (i : X) := (Real.sqrt (p i) : ℂ)

omit [Fintype X] in
theorem norm (n : ∀ i, 0 ≤ p i) (i : X) : Complex.normSq (vector p i) = p i := by
  rw [vector,Complex.normSq_ofReal,← sq,Real.sq_sqrt (n i)]

theorem unit (n : ∀ i, 0 ≤ p i) (w : ∑ i, p i = 1) : dot (vector p) (vector p) = 1 := by
  rw [dot_self,Complex.ofReal_eq_one]
  change ∑ i, Complex.normSq (vector p i) = 1
  simp only [norm n,w]

theorem probability (h : UnitaryClock.Levels F) (n : ∀ i, 0 ≤ p i) :
    OddLag.weight (diagonal h) (vector p) = p := by
  funext i
  rw [OddLag.weight,diagonal]
  simp only [Matrix.conjTranspose_one,Matrix.one_mulVec,norm n]

theorem model (h : UnitaryClock.Levels F) (n : ∀ i, 0 ≤ p i) (w : ∑ i, p i = 1) :
    dot (vector p) (vector p) = 1 ∧
      (¬ OddLag.Balanced (diagonal h) (vector p) ↔
        ∃ k, OddLag.First p (OddLag.center p F) k) := by
  rw [OddLag.Balanced,probability h n,OddLag.first]
  exact ⟨unit n w,Iff.rfl⟩

end ClockNetwork.OddFlip
