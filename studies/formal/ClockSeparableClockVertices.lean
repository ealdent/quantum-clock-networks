import Formal.ClockSeparableClockBits

/-!
Four families of conditional preparations enable both tones,
one of them, or neither. Both phases are unrestricted.
The inactive bits supply the balancing classical randomness.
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

theorem product_amplitude (a b : Bool → ℂ) (j : Bool) :
    amplitude (Apparatus.product a b) j =
      if j then (weight a : ℂ) * cross b else cross a * (weight b : ℂ) := by
  cases j <;>
    simp only [amplitude,edges,if_true,Bool.false_eq_true,if_false,Apparatus.product,
      map_mul,cross,weight,Fintype.sum_bool,Complex.ofReal_add,Complex.normSq_eq_conj_mul_self]
    <;> ring

def levelMass (d : Site) := budget d.1 * budget d.2
def signals (d : Site) (x y : ℝ) (j : Bool) :=
  if j then (budget d.1 : ℂ) * component d.2 y else component d.1 x * (budget d.2 : ℂ)

theorem corners (d : Site) (r x y : ℝ) : Build r (levelMass d) (signals d x y) := by
  have u : ∀ k, bank d x y k * bank d 0 0 k =
      Apparatus.product (oneBit d.1 x k.1 * oneBit d.1 0 k.1)
        (oneBit d.2 y k.2 * oneBit d.2 0 k.2) := by
    intro k
    funext i
    exact mul_mul_mul_comm ..
  refine prepare r (fair Site) (fun k => bank_weight d k x y)
    (fun k => bank_weight d k 0 0) (balanced d x y) (balanced d 0 0) ?_ ?_
  · intro k
    rw [u,mass_product,(pair_values ..).1,(pair_values ..).1]
    rfl
  intro k
  funext j
  rw [u,product_amplitude,(pair_values ..).1,(pair_values ..).1,
      (pair_values ..).2,(pair_values ..).2]
  rfl

theorem idle (r : ℝ) : Build r 1 0 := by
  have e : signals (false,false) 0 0 = 0 := by funext j;cases j <;> simp [signals,component]
  simpa [levelMass,budget,e] using corners (false,false) r 0 0

end ClockNetwork.SeparableClock
