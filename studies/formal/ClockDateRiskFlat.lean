import Formal.ClockDateRiskAny

/-!
For flat states, convert DateReader.errors in the projector units to sums of conditional error probabilities. The overlap convention counts each distinct ordered pair.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateRisk
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open DateReader
variable {f g : ℝ → ℝ} {x y η : ℝ} {R K : Mat Z}

omit [Fintype I] in
theorem family (p : 0 ≤ c) (q : ∀ i, State (U i)) (v : ∀ i, Flat c (U i)) :
    Family (DateReader.tests c U) :=
  ⟨fun i => (q i).positive.smul p, fun i => DateReader.square (v i)⟩

theorem risk_eq (c : ℝ) (q : ∀ i, State (U i)) (M : I → Operator Z) :
    risk (DateReader.tests c U) M = c * DateReader.errors M U := by
  rw [risk,DateReader.errors,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [DateReader.tests,mistake,probability,Matrix.mul_smul,Matrix.trace_smul,
    (q i).normalized,Complex.real_smul,Complex.re_ofReal_mul,Complex.one_re,mul_sub]

theorem pair_sum (h : Family P) :
    loss (base P) = TickLimit.cross P := by
  rw [loss,base,TickLimit.cross,mul_sum,Matrix.trace_sum,Matrix.trace_sum,
    Complex.re_sum,Complex.re_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have t : (P i).trace.re = ∑ j, if i = j then (P j * P i).trace.re else 0 := by
    rw [sum_ite_eq,if_pos (mem_univ i),h.proj]
  rw [t,sum_mul,Matrix.trace_sum,Complex.re_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_mul_comm (P j)]
  split <;> simp

theorem loss_eq (p : 0 ≤ c) (q : ∀ i, State (U i)) (v : ∀ i, Flat c (U i)) :
    loss (base (DateReader.tests c U)) = c^2 * TickLimit.cross U := by
  rw [pair_sum (family p q v),TickLimit.cross,TickLimit.cross,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split
  · rw [mul_zero]
  simp only [DateReader.tests,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,
    Complex.re_ofReal_mul,pow_two,mul_assoc]

def value (c : ℝ) (U : I → Mat Z) := c * TickLimit.cross U
def reader (c : ℝ) (U : I → Mat Z) (o : I) := pretty (DateReader.tests c U) o
def denom (x : ℝ) := (1+Real.sqrt (1+x))^2

theorem converse (p : 0 < c) (q : ∀ i, State (U i)) (v : ∀ i, Flat c (U i))
    (g : 0 ≤ η) (e : c^2 * TickLimit.cross U ≤ η^2) (d : Reservoir.POVM M) :
    value c U ≤ denom η * DateReader.errors M U := by
  have h := necessary (family p.le q v) d g ((loss_eq p.le q v).trans_le e)
  rw [loss_eq p.le q v,risk_eq c q] at h
  apply le_of_mul_le_mul_left _ p
  unfold value denom
  linarith only [h]

end ClockNetwork.DateRisk
