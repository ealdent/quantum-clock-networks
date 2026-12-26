import Formal.ClockCloningIntegral
import Formal.ClockCloningColumns

/-!
Normalized phase states and Parseval with the input and test-state factors.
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

def input (d : ℕ) (z : Circle) (i : ZMod d) := amp d * mode (-(i.val:ℤ)) z

theorem uniform_input (z : Circle) (i : ZMod d) :
    Complex.normSq (input d z i) = 1 / (d:ℝ) := by
  rw [input,map_mul,amp_unit,mode]
  simp [Complex.normSq_eq_norm_sq]

theorem input_weight (d : ℕ) [NeZero d] (z : Circle) :
    weight (input d z) = 1 := by
  simp [weight,uniform_input,ZMod.card, (Ensemble.dp d).ne']

theorem average {n : J → ℤ} (p : Function.Injective n) (u : J → ℂ) (k : ℕ) (d : ℕ) :
    (∫ z, Complex.normSq (amp d ^ k * polynomial n u z) ∂RingHaar.uniform) =
      weight u / (d:ℝ)^k := by
  simp only [map_mul,map_pow,amp_unit,integral_const_mul,parseval p,div_pow,one_pow]
  ring

def firstAmp (A : Matrix3 d) (z : Circle) (k : ZMod d) :=
  ∑ j, conj (input d z j) * applyMap A (input d z) j k

def bothAmp (A : Matrix3 d) (z : Circle) :=
  ∑ k, conj (input d z k) * firstAmp A z k

def firstMass (A : Matrix3 d) (z : Circle) := weight (firstAmp A z)
def jointMass (A : Matrix3 d) (z : Circle) := Complex.normSq (bothAmp A z)

theorem output_poly (A : Matrix3 d) (z : Circle) (j k : ZMod d) :
    applyMap A (input d z) j k = amp d ^ 1 *
      polynomial (fun i : ZMod d => -(i.val:ℤ)) (fun i => A i j k) z := by
  simp only [applyMap,input,polynomial,pow_one,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem output_average (A : Matrix3 d) (j k : ZMod d) :
    (∫ z, Complex.normSq (applyMap A (input d z) j k) ∂RingHaar.uniform) =
      (∑ i, Complex.normSq (A i j k)) / d := by
  have p : Function.Injective (fun i : ZMod d => -(i.val:ℤ)) := by
    intro i l h
    exact ZMod.val_injective d (Nat.cast_injective (R:=ℤ) (neg_injective h))
  simp only [output_poly,average p]
  rw [pow_one,weight]

end ClockNetwork.Cloning
