import Formal.ClockRelativeClockReverse

/-!
Random wiring can correlate the two hidden permutations. Each mismatch of permutation parity reverses the bias. Origin and basis choices may even depend on the wiring ticket.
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
variable {I : Type} [Fintype I] {δ ε : ℝ}

structure Wiring (I : Type) [Fintype I] where
  weight : I → ℝ
  positive : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1
  first : I → Order
  second : I → Order

def Wiring.error (w : Wiring I) :=
  ∑ i, w.weight i * (if parity (w.first i) = parity (w.second i) then 0 else 1)

def Wiring.rate (w : Wiring I) (T : Operator (Ports X × Ports Y))
    (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ) (t : I → ℝ) (W : I → Mat (X × X))
    (B : Model V) (y : Y → ℂ) (l : Fin 3 → ℝ) (s : I → ℝ) (R : I → Mat (Y × Y))
    (a b : Bool) :=
  ∑ i, w.weight i * success T C x d (w.first i) (t i) (W i) B y l (w.second i) (s i) (R i) a b

def attenuate (δ v : ℝ) := 1/2 + (1-2*δ)*(v-1/2)

theorem orientation (p q : Order) :
    parity p * parity q = 1-2*(if parity p = parity q then 0 else 1) := by
  unfold parity
  split_ifs <;> norm_num at *

theorem attenuated (w : Wiring I) (C : Model U) (h : dot x x = 1) (d : Fin 3 → ℝ)
    (B : Model V) (g : dot y y = 1) (l : Fin 3 → ℝ) (t s : I → ℝ)
    {W : I → Mat (X × X)} {R : I → Mat (Y × Y)}
    (e : ∀ i, BasisChange (W i)) (f : ∀ i, BasisChange (R i)) (u v : Bool) :
    w.rate (compare C x d B y l) C x d t W B y l s R u v =
      attenuate w.error (value C x d B y l) := by
  let mismatch (i : I) : ℝ := if parity (w.first i) = parity (w.second i) then 0 else 1
  let r := bias C x d * bias B y l
  have z (i : I) : w.weight i *
      success (compare C x d B y l) C x d (w.first i) (t i) (W i)
        B y l (w.second i) (s i) (R i) u v =
      w.weight i * ((1+r)/2) - w.weight i * mismatch i * r := by
    rw [success,calibrated_pair C h d B g l _ _ _ _ _ _ (e i) (f i),orientation]
    unfold r mismatch
    ring
  rw [Wiring.rate]
  simp only [z,sum_sub_distrib,← sum_mul,w.total]
  unfold attenuate Wiring.error value mismatch r
  ring

theorem monotone (p : δ ≤ ε) (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ)
    (B : Model V) (y : Y → ℂ) (l : Fin 3 → ℝ) :
    attenuate ε (value C x d B y l) ≤ attenuate δ (value C x d B y l) := by
  have k := mul_nonneg (gain_nonnegative C x d) (gain_nonnegative B y l)
  unfold attenuate value
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right <;> linarith

end ClockNetwork.RelativeClock
