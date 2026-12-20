import Formal.ClockSeparableClockPrivacy

/-!
Randomize by an independent quarter turn at each of the four
basis states. Apply the conjugate rotation to the second
half. A product input remains a product for each ticket.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SeparableClock
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead BinaryStates Selection Witness DualTone ClockTrials
open scoped ComplexConjugate
variable {r s u β t δ ε : ℝ} {p q n : ℕ} {f j : Bool}
variable {I : Type} [Fintype I] {ρ : Mat Joint}
variable {w : I → ℝ} {v : I → Joint → ℂ} {m : ℝ} {z : Bool → ℂ}
variable {a b : Site → ℂ} {σ : I → Mat Joint}

abbrev Key := Site → ZMod 4

def root (x : ZMod 4) : ℂ :=
  if x = 0 then 1 else if x = 1 then Complex.I else if x = 2 then -1 else -Complex.I

def rotateKey (i : Site) := Equiv.addRight (fun j : Site => if i=j then (1:ZMod 4) else 0)
def mask (i j : Site) := if i=j then Complex.I else 1
def left (a : Site → ℂ) (x : Key) (i : Site) := root (x i) * a i
def right (b : Site → ℂ) (x : Key) (i : Site) := conj (root (x i)) * b i
def ticket (a b : Site → ℂ) (x : Key) := Apparatus.product (left a x) (right b x)

theorem modulus (x : ZMod 4) : ‖root x‖ = 1 := by
  unfold root
  split_ifs <;> simp

theorem successor (x : ZMod 4) : root (x+1) = Complex.I * root x := by
  have d : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by revert x;decide
  rcases d with rfl|rfl|rfl|rfl <;>
    simp +decide [root]

theorem modulated (x : Key) (i j : Site) :
    root (rotateKey i x j) = mask i j * root (x j) := by
  change root (x j + (if i=j then 1 else 0)) = _
  by_cases k : i=j <;> simp [mask,k,successor]

theorem reversible (a b : Site → ℂ) (x : Key) :
    weight (left a x) = weight a ∧ weight (right b x) = weight b := by
  simp [weight,left,right,Complex.normSq_eq_norm_sq,modulus]

theorem unchanged (a b : Site → ℂ) (x : Key) :
    code (ticket a b x) = fun i => a i * b i := by
  funext i
  rw [code,ticket,Apparatus.product,left,right,mul_mul_mul_comm,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,modulus,one_pow,Complex.ofReal_one,one_mul]

end ClockNetwork.SeparableClock
