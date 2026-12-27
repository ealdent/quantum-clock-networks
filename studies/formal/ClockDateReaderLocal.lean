import Formal.ClockDateReaderEstimate

/-!
A simultaneous reader for states with known positive tests that fix them. The guarantee holds on every label separately, including states with intersecting supports.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateReader
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}


def loadAt (P U : I → Mat Z) (i : I) :=
  ∑ j, if i = j then 0 else (P j*U i).trace.re

theorem load_eq (q : State (U i)) (e : P i*U i = U i) :
    loadAt P U i = (base P * U i).trace.re - 1 := by
  have z : (1:ℝ) = ∑ j, if i = j then (P j*U i).trace.re else 0 := by
    rw [sum_ite_eq,if_pos (mem_univ i),e,q.normalized,Complex.one_re]
  rw [loadAt,base,z,sum_mul,Matrix.trace_sum,Complex.re_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by split <;> simp

theorem local_error (h : ∀ i, (P i).PosSemidef) (q : State (U i)) (e : P i*U i = U i)
    (o : I) :
    1-probability (reader P o i) (U i) ≤ loadAt P U i := by
  rw [load_eq q e]
  exact error h q e o

theorem simultaneously (h : ∀ i, (P i).PosSemidef) (q : ∀ i, State (U i))
    (e : ∀ i, P i*U i = U i) (o : I) :
    Reservoir.POVM (reader P o) ∧
    (∀ H, (∀ i, Commute H (P i)) → ∀ i, Commute H (mat (reader P o i))) ∧
    ∀ i, 1-probability (reader P o i) (U i) ≤ loadAt P U i :=
  ⟨povm h o,fun _ c i => conserves h c o i,fun i => local_error h (q i) (e i) o⟩

end ClockNetwork.DateReader
