import Formal.ClockPhaseAccuracyTight

/-!
The true local generator G can differ from the nominal
one F. Allow an additional common phase profile L.
Compute the entire phase error before taking its norm.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseAccuracy
open Readout Resonance Register Offset Apparatus Grouped

open Real
open BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {u : Z → ℂ} {e : Z → ℂ} {α β γ x y : ℝ}
variable {G : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}
open ExchangeRead (twins shifted)
open scoped Kronecker
variable {U : Bool → Operator (Z × Z)} {L : Z → ℝ} {D : Operator (Z × Z)}
variable {ε η τ : ℝ} {b : Bool}

def drift (F G L : Z → ℝ) (t : ℝ) (i : Z) := L i + (G i - F i)*t

def joint (F G L : Z → ℝ) (t s : ℝ) (f : Bool) (x : Z × Z) :=
  drift F G L t x.1 + drift F G L (t + signed f s) x.2

omit [Fintype Z] in
theorem combine (p q : Z → ℂ) (ρ : Mat Z) :
    rotate p (rotate q ρ) = rotate (p*q) ρ := by
  ext i j : 1
  simp only [rotate,Pi.mul_apply,map_mul]
  ring

omit [Fintype Z] in
theorem port (F G L : Z → ℝ) (ρ : Mat Z) (t : ℝ) :
    shifted G (rotate (twist L) ρ) t =
      rotate (twist (drift F G L t)) (shifted F ρ t) := by
  have a (i : Z) :
      ExchangeRead.phase G t i * twist L i =
      twist (drift F G L t) i * ExchangeRead.phase F t i := by
    rw [ExchangeRead.phase,ExchangeRead.phase,twist,twist,← ToneRead.add,← ToneRead.add,drift]
    congr 1;ring
  rw [ExchangeRead.shifted,ExchangeRead.shifted,combine,combine]
  exact congrArg (fun d => rotate d ρ) (funext a)

omit [Fintype Z] in
theorem two (F G L : Z → ℝ) (ρ : Mat Z) (t s : ℝ) (f : Bool) :
    twins G (rotate (twist L) ρ) t s f =
      rotate (twist (joint F G L t s f)) (twins F ρ t s f) := by
  rw [twins,port F,port F]
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [twins,rotate,twist,joint,ToneRead.add,Matrix.kronecker_apply,map_mul]
  ring

end ClockNetwork.PhaseAccuracy
