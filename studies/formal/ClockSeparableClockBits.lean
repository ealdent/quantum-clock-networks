import Formal.ClockSeparableClockPopulation

/-!
Each local bit can be either a fixed basis vector selected
by a fair bit or a flat qubit carrying a chosen phase. The
two copies use the same fixed bit when a tone is disabled.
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

def oneBit (on : Bool) (x : ℝ) (k : Bool) := if on then ToneRead.bit x else Meter.ket k
def bank (d : Site) (x y : ℝ) (k : Site) :=
  Apparatus.product (oneBit d.1 x k.1) (oneBit d.2 y k.2)
def budget (d : Bool) : ℝ := if d then 1/2 else 1
def component (d : Bool) (x : ℝ) : ℂ := if d then spin x / 2 else 0
def cross (c : Bool → ℂ) := 2 * conj (c false) * c true

theorem normalized (d k : Bool) (x : ℝ) : weight (oneBit d x k) = 1 := by
  cases d
  · cases k <;> simp [oneBit,Meter.ket,weight]
  exact ToneRead.normalized _

theorem level (d i : Bool) (x : ℝ) :
    ∑ k, Complex.normSq (oneBit d x k i) = 1 := by
  cases d
  · cases i <;> simp [oneBit,Meter.ket]
  norm_num [oneBit,ToneRead.coordinate]

theorem balanced (d : Site) (x y : ℝ) : Balanced (uniform Site) (bank d x y) := by
  intro i
  rw [Fintype.sum_prod_type]
  have e : ∀ k : Site, uniform Site k = 1/4 := fun _ => by
    norm_num [uniform,Site]
  simp only [e,bank,Apparatus.product,map_mul,← mul_sum,level,mul_one]

theorem bank_weight (d k : Site) (x y : ℝ) : weight (bank d x y k) = 1 := by
  rw [bank,mass_product,normalized,normalized,one_mul]

theorem pair_values (d k : Bool) (x : ℝ) :
    weight (oneBit d x k * oneBit d 0 k) = budget d ∧
    cross (oneBit d x k * oneBit d 0 k) = component d x := by
  cases d
  · cases k <;> simp [oneBit,budget,component,cross,weight,Meter.ket]
  constructor
  · norm_num [oneBit,weight,Fintype.sum_bool,ToneRead.coordinate,budget]
  have z : spin 0 = 1 := by simp [spin,rotation]
  have l : (↑(Real.sqrt 2):ℂ)^2 = 2 := by rw [← Complex.ofReal_pow]; norm_num
  rw [sq] at l
  simp only [cross,oneBit,if_true,Pi.mul_apply,ToneRead.bit,Bool.false_eq_true,if_false,z,
    div_mul_div_comm,l,component,map_div₀,map_ofNat,map_mul,map_one]
  ring

end ClockNetwork.SeparableClock
