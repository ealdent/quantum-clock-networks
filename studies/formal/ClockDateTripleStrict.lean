import Formal.ClockDateTripleOpposite

/-!
Once three dates are present the same binary data coexist with strictly different multihypothesis optima. The comparison is strict at each finite size.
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

theorem compare (p : 1 < n) (a : 0 < x) (b : x ≤ 1) :
    DateEdges.result n x < DateEdges.result n (-x) := by
  have w : 0 < n := by omega
  obtain ⟨⟨s,t⟩,⟨g,h⟩⟩ := signs p a b
  have k : (1:ℝ) < n := by exact_mod_cast p
  have z : 0 < swing n x := by
    have i := (lt_div_iff₀ (show (0:ℝ) < n by positivity)).mp
      (show 0 < swing n x / n from positive w a)
    simpa only [zero_mul] using i
  have m : swing n x / n < swing n x :=
    (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  have c : swing n (-x) = -swing n x := by rw [DateEdges.swing,DateEdges.swing,neg_mul]
  have v : -1 < swing n x := (DateEdges.inside w s t).1
  have r := (DateEdges.inside w g h).1
  have u : 0 < swing n x / n := positive w a
  have o : small n (-x) < special n x := by
    rw [DateEdges.small,DateEdges.special,c,neg_div,sub_neg_eq_add]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have l : special n (-x) < small n x := by
    rw [DateEdges.special,DateEdges.small]
    exact Real.sqrt_lt_sqrt (by linarith) (by rw [c]; linarith)
  have f : 0 < small n (-x) + special n (-x) :=
    add_pos (DateEdges.weights w g h).1 (DateEdges.weights w g h).2.1
  rw [DateEdges.result,DateEdges.result,neg_sq]
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (pow_lt_pow_left₀ (by linarith) f.le (by decide))

def optimal (n : ℕ) (x : ℝ) := best (dates n x) (Legal (DateEdges.energy n))

theorem separation (p : 1 < n) (a : 0 < x) (b : x ≤ 1) :
    optimal n x < optimal n (-x) := by
  obtain ⟨⟨s,t⟩,⟨g,h⟩⟩ := signs p a b
  have w : 0 < n := by omega
  have d := (DateEdges.calibrated n).1
  rw [optimal,optimal,DateEdges.optimum_clock w s t (L:=Legal (DateEdges.energy n)) d,
    DateEdges.optimum_clock w g h (L:=Legal (DateEdges.energy n)) d]
  exact compare p a b

end ClockNetwork.DateTriple
