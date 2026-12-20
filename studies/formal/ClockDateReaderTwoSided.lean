import Formal.ClockDateReaderNecessary

/-!
For equal-rank normalized projectors total error lies between two explicit multiples of the total overlap. The constructed reader also bounds the worst individual error.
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
variable {c : ℝ} {M : I → Operator Z}


def calibrated (c : ℝ) (U : I → Mat Z) (o : I) := reader (tests c U) o

theorem total_load (c : ℝ) (U : I → Mat Z) :
    ∑ i, loadAt (tests c U) U i = c * TickLimit.cross U := by
  rw [TickLimit.cross,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [loadAt,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [tests,Matrix.smul_mul,Matrix.trace_smul,Complex.real_smul,
    Complex.re_ofReal_mul,Matrix.trace_mul_comm]
  split
  · rw [mul_zero]
  rfl

theorem achieves (p : 0 ≤ c) (q : ∀ i, State (U i)) (v : ∀ i, Flat c (U i)) (o : I) :
    let R := calibrated c U o
    Reservoir.POVM R ∧
    (∀ H, (∀ i, Commute H (U i)) → ∀ i, Commute H (mat (R i))) ∧
    errors R U ≤ c * TickLimit.cross U ∧
    ∀ i, mistake R U i ≤ c * TickLimit.cross U := by
  have a : ∀ i, (tests c U i).PosSemidef := fun i => (q i).positive.smul p
  obtain ⟨h,t,g⟩ := simultaneously a q v o
  have x : errors (calibrated c U o) U ≤ c * TickLimit.cross U :=
    (sum_le_sum fun i _ => g i).trans_eq (total_load c U)
  refine ⟨h,fun H b => t H (fun i => ?_),x,fun i => ?_⟩
  · rw [tests]
    show _ * _ = _ * _
    rw [Matrix.mul_smul,Matrix.smul_mul,(b i).eq]
  exact (single_le_sum (f:=mistake (calibrated c U o) U)
    (fun i _ => nonnegative h (q i)) (mem_univ i)).trans x

theorem converse (p : 0 ≤ c) (q : ∀ i, State (U i)) (v : ∀ i, Flat c (U i))
    (h : Reservoir.POVM M) :
    c * TickLimit.cross U ≤ 2*(Fintype.card I:ℝ)*errors M U :=
  needed h q p fun i => ceiling p (q i) (v i)

end ClockNetwork.DateReader
