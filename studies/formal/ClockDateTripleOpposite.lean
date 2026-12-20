import Formal.ClockDateTripleBinary

/-!
Reversing the population bias leaves every two-date comparison unchanged, including its optimum measured probability, and reverses every three-date cyclic trace.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateTriple
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open DateReader (base Flat Legal)
open DateRisk (best)
open BandClock (band Site localClock)
variable {d n : ℕ} {x y u v w α β η : ℝ}
variable {D K W J : Mat Z} {F : Z → ℝ}
open DateEdges (basis level scale swing small special input dates)
variable {i j k : Fin d} {o : Fin d}
variable {q a : ℝ}
variable {l m r : Fin (n+1)}

theorem odd (n : ℕ) (x : ℝ) : factor n (-x) = -factor n x := by
  rw [factor,factor,DateEdges.swing,DateEdges.swing,neg_mul,neg_div]

theorem positive (p : 0 < n) (b : 0 < x) : 0 < factor n x := by
  have t : 1/((n:ℝ)+1) < 1 := (div_lt_one (by positivity)).mpr
    (by linarith [show 0 < (n:ℝ) by positivity])
  exact div_pos (mul_pos b (Real.sqrt_pos.mpr (sub_pos.mpr t))) (by positivity)

theorem signs (p : 1 < n) (a : 0 < x) (b : x ≤ 1) :
    (-1 ≤ x ∧ x < n) ∧ (-1 ≤ -x ∧ -x < n) := by
  have t : (1:ℝ) < n := by exact_mod_cast p
  constructor <;> constructor <;> linarith

theorem identical (p : 1 < n) (a : 0 < x) (b : x ≤ 1) (e : l ≠ m) :
    (dates n x l * dates n x m).trace = (dates n (-x) l * dates n (-x) m).trace ∧
    Binary (Epoch.law (DateEdges.energy n)) (dates n x l) (dates n x m) (success n x) ∧
    Binary (Epoch.law (DateEdges.energy n)) (dates n (-x) l) (dates n (-x) m) (success n x) := by
  obtain ⟨⟨g,h⟩,⟨t,u⟩⟩ := signs p a b
  have w : 0 < n := by omega
  refine ⟨?_,clock w g h e,?_⟩
  · rw [pair w g h e,pair w t u e,odd,neg_sq]
  simpa only [success,odd,neg_sq] using clock w t u e

theorem opposite (p : 1 < n) (a : 0 < x) (b : x ≤ 1)
    (e : l ≠ m) (f : m ≠ r) (g : r ≠ l) :
    0 < (dates n x l * dates n x m * dates n x r).trace.re ∧
    (dates n (-x) l * dates n (-x) m * dates n (-x) r).trace =
      -(dates n x l * dates n x m * dates n x r).trace := by
  obtain ⟨⟨s,t⟩,⟨u,v⟩⟩ := signs p a b
  have w : 0 < n := by omega
  rw [triangle w s t e f g,triangle w u v e f g,odd,Complex.ofReal_re]
  exact ⟨pow_pos (positive w a) _,by push_cast;ring⟩

end ClockNetwork.DateTriple
