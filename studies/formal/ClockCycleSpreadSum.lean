import Formal.ClockCycleSpreadDepth

/-!
Expand the imaginary trace and reorder the nonnegative bounds on the layers. Each fixed layer sums to a product of three opposite-end gaps.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleSpread
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z : Type} [Fintype Z] {A B C D X Y : Mat Z}
variable {i j k l : ℕ} {d n : ℕ}
variable {α β γ : ℕ → ℝ} {P Q R : ℕ → Mat Z}

def spreadProduct (d : ℕ) (α β γ : ℕ → ℝ) :=
  ∑ l ∈ range (d/2), gapAt d α l * gapAt d β l * gapAt d γ l

def cube (d : ℕ) (α : ℕ → ℝ) := ∑ l ∈ range (d/2), (gapAt d α l)^3

theorem expand (p : Layers A α P) (q : Layers B β Q) (r : Layers C γ R) :
    4 * imag A B C = ∑ i ∈ range (Fintype.card Z), ∑ j ∈ range (Fintype.card Z),
      ∑ k ∈ range (Fintype.card Z),
        4*(dropAt α i * dropAt β j * dropAt γ k * imag (P i) (Q j) (R k)) := by
  rw [p.expand,q.expand,r.expand,imag]
  simp only [sum_mul]
  simp only [mul_sum,sum_mul]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_sum,Matrix.trace_smul,
    Complex.im_sum,Complex.real_smul,Complex.im_ofReal_mul,mul_sum,imag]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

theorem regroup (d : ℕ) (α β γ : ℕ → ℝ) :
    ∑ i ∈ range d, ∑ j ∈ range d, ∑ k ∈ range d,
      ∑ l ∈ range (d/2), term d α l i * term d β l j * term d γ l k =
      spreadProduct d α β γ := by
  have t (i j : ℕ) :
      ∑ k ∈ range d, ∑ l ∈ range (d/2), term d α l i * term d β l j * term d γ l k =
        ∑ l ∈ range (d/2), term d α l i * term d β l j * gapAt d γ l := by
    rw [sum_comm]
    apply sum_congr rfl
    intro l e
    rw [← mul_sum,spread _ (mem_range.mp e)]
  have m (i : ℕ) :
      ∑ j ∈ range d, ∑ l ∈ range (d/2), term d α l i * term d β l j * gapAt d γ l =
        ∑ l ∈ range (d/2), term d α l i * gapAt d β l * gapAt d γ l := by
    rw [sum_comm]
    apply sum_congr rfl
    intro l e
    rw [← sum_mul,← mul_sum,spread _ (mem_range.mp e)]
  simp_rw [t,m]
  rw [sum_comm,spreadProduct]
  apply sum_congr rfl
  intro l e
  rw [← sum_mul,← sum_mul,spread _ (mem_range.mp e)]

theorem layers (p : Layers A α P) (q : Layers B β Q) (r : Layers C γ R) :
    4 * |imag A B C| ≤ spreadProduct (Fintype.card Z) α β γ := by
  rw [← abs_of_pos (by norm_num : (0:ℝ)<4),← abs_mul,expand p q r,← regroup]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i e => ?_)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j f => ?_)
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ g =>
    single p q r (mem_range.mp e) (mem_range.mp f) (mem_range.mp g))

theorem identical (d : ℕ) (α : ℕ → ℝ) : spreadProduct d α α α = cube d α := by
  simp only [spreadProduct,cube,pow_succ,pow_zero,one_mul]

end ClockNetwork.CycleSpread
