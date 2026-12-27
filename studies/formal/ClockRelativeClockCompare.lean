import Formal.ClockRelativeClockMeter

/-!
Compare local cycle decisions. Every pair of signs and every common shuffle has the same correctness probability. The effect conserves the additive laws on the two banks separately.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RelativeClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange Actions)
open UnitaryClock (Model)
open ShellSign (Allowed)
open ParityRead (agree)
open OddScore (edge)
open BlindFrame (repeatOn)
open scoped Matrix ComplexOrder MatrixOrder Kronecker ComplexConjugate Matrix.Norms.Frobenius
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U : Mat X} {V : Mat Y} {C : Model U} {B : Model V}
variable {x : X → ℂ} {y : Y → ℂ}
variable {W : Mat (X × X)} {R : Mat (Y × Y)}
variable {d l : Fin 3 → ℝ} {t s a b : ℝ}
local instance (priority := 2000) : DecidableEq (Fin 3) := fun i j => Classical.propDecidable (i=j)
local instance (priority := 2100) : DecidableEq (X × X) := fun i j => Classical.propDecidable (i=j)
variable {T : Operator (Ports X × Ports Y)} {p q : Order}

def compare (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ)
    (B : Model V) (y : Y → ℂ) (l : Fin 3 → ℝ) :=
  agree (reader C x d) (reader B y l)

def fits (T : Operator (Ports X × Ports Y)) :=
  Effect T ∧ ∀ F : X × X → ℝ, ∀ J : Y × Y → ℝ,
    Commute (Epoch.law (BatchRead.jointEnergy (RayFrame.energy (Fin 3) F)
      (RayFrame.energy (Fin 3) J))) (mat T)

theorem conserved (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ)
    (B : Model V) (y : Y → ℂ) (l : Fin 3 → ℝ) : fits (compare C x d B y l) :=
  ⟨ParityRead.valid (legal C x d).1 (legal B y l).1,fun F J =>
    ParityRead.conserve ((legal C x d).2 F) ((legal B y l).2 J)⟩

def correct (T : Operator (Ports X × Ports Y)) (A : Mat (Ports X)) (K : Mat (Ports Y))
    (a b : Bool) :=
  if a = b then probability T (A ⊗ₖ K) else 1-probability T (A ⊗ₖ K)

def value (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ)
    (B : Model V) (y : Y → ℂ) (l : Fin 3 → ℝ) :=
  (1 + bias C x d * bias B y l)/2

theorem calibrated_pair (C : Model U) (h : dot x x = 1) (d : Fin 3 → ℝ)
    (B : Model V) (g : dot y y = 1) (l : Fin 3 → ℝ)
    (p q : Order) (a b : Bool) (t s : ℝ) (w : BasisChange W) (r : BasisChange R) :
    correct (compare C x d B y l) (trial C x d p a t W) (trial B y l q b s R) a b =
      (1+parity p*parity q*(bias C x d*bias B y l))/2 := by
  have e := ParityRead.yes (legal C x d).1 (reader B y l)
    (state C h (schedule d p a) t w) (state B g (schedule l q b) s r)
  change probability (compare C x d B y l) (trial C x d p a t W ⊗ₖ trial B y l q b s R) =
    1/2+(2*probability (reader C x d) (trial C x d p a t W)-1)*
      (2*probability (reader B y l) (trial B y l q b s R)-1)/2 at e
  rw [calibrated C h d p a t w,calibrated B g l q b s r] at e
  simp only [correct,e]
  cases a <;> cases b <;> norm_num [sign] <;> ring

theorem aligned (C : Model U) (h : dot x x = 1) (d : Fin 3 → ℝ)
    (B : Model V) (g : dot y y = 1) (l : Fin 3 → ℝ)
    (p q : Order) (z : parity p = parity q) (a b : Bool) (t s : ℝ)
    (w : BasisChange W) (r : BasisChange R) :
    correct (compare C x d B y l) (trial C x d p a t W) (trial B y l q b s R) a b =
      value C x d B y l := by
  rw [calibrated_pair C h d B g l p q a b t s w r,z,square,one_mul,value]

end ClockNetwork.RelativeClock
