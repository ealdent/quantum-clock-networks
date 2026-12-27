import Formal.ClockCloningTangent

/-!
For unit first fidelity keep the input, append a fixed second basis state, and accept with certainty.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]
open MeasureTheory
open scoped RingHaar

namespace Operational

def append (d : ℕ) : Bool → Matrix3 d := fun b i j k =>
  if b = false ∧ k = 0 then if i = j then 1 else 0 else 0

theorem append_action (b : Bool) (u : Row d) (j k : ZMod d) :
    applyMap (append d b) u j k = if b = false ∧ k = 0 then u j else 0 := by
  unfold applyMap append
  split <;> simp_all

theorem append_norm (u : Row d) : ∑ b, normOut (append d b) u = weight u := by
  simp [normOut,append_action,ite_and,apply_ite Complex.normSq,weight]

theorem append_contract (d : ℕ) [NeZero d] : Contractive (append d) := fun u => (append_norm u).le

theorem append_first (b : Bool) (z : Circle) (k : ZMod d) :
    firstAmp (append d b) z k = if b = false ∧ k = 0 then 1 else 0 := by
  simp only [firstAmp,append_action]
  split
  · have h := congrArg Complex.ofReal (input_weight d z)
    simp only [weight,Complex.ofReal_sum,Complex.ofReal_one,← Complex.mul_conj] at h
    simpa only [mul_comm] using h
  simp

theorem append_constant (d : ℕ) [NeZero d] (z : Circle) :
    ∑ b, normOut (append d b) (input d z) = 1 := by rw [append_norm,input_weight]

theorem append_acceptance (d : ℕ) [NeZero d] : acceptance (append d) = 1 := by
  simp only [acceptance,append_constant]
  simp

theorem append_match (d : ℕ) [NeZero d] : localFidelity (append d) = 1 := by
  simp [localFidelity,firstMass,weight,append_first,append_acceptance,Finset.filter_eq']

theorem append_both (d : ℕ) [NeZero d] : jointFidelity (append d) = 1/d := by
  simp [jointFidelity,jointMass,bothAmp,append_first,append_acceptance,
    uniform_input]

end Operational

end ClockNetwork.Cloning
