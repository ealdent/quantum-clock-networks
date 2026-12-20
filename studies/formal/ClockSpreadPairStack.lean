import Formal.ClockSpreadPairLabels

/-!
Direct sums of independent two-level blocks and the possible middle level. Products and adjoints operate separately, and the traces add.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SpreadPair
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open CycleProbe (omega changeBasis)
open ExchangeRead (shifted)
open UnitaryAverage (BasisChange)
open CycleSpread (ListOf Profile imag)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z : Type} [Fintype Z] {A B C D X Y : Mat Z}
variable {i j k d n : ℕ} {a b c u v w : ℝ} {s t : ℝ}
variable {α β γ : ℕ → ℝ} {z : ℂ}

def stack (L : Half d → Mat (Fin 2)) (M : Mat (Spare d)) : Mat (Space d) :=
  Matrix.fromBlocks (Matrix.blockDiagonal L) 0 0 M

theorem product (L R : Half d → Mat (Fin 2)) (M N : Mat (Spare d)) :
    stack L M * stack R N = stack (fun i => L i * R i) (M*N) := by
  simp only [stack,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
    Matrix.blockDiagonal_mul]

theorem adjoint (L : Half d → Mat (Fin 2)) (M : Mat (Spare d)) :
    (stack L M).conjTranspose = stack (fun i => (L i).conjTranspose) M.conjTranspose := by
  simp only [stack,Matrix.fromBlocks_conjTranspose,Matrix.blockDiagonal_conjTranspose,
    Matrix.conjTranspose_zero]

theorem total (L : Half d → Mat (Fin 2)) (M : Mat (Spare d)) :
    (stack L M).trace = (∑ i, (L i).trace) + M.trace := by
  rw [← Matrix.trace_blockDiagonal]
  simp only [stack,Matrix.trace,Fintype.sum_sum_type,Matrix.diag_apply,Space,
    Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₂]

def build (d : ℕ) : Mat (Space d) := stack (fun _ => basis) (1:Mat (Spare d))

theorem unitary (d : ℕ) : BasisChange (build d) := by
  rw [BasisChange,build,adjoint,product,Matrix.conjTranspose_one,one_mul]
  have h : basis.conjTranspose * basis = 1 := by
    have k := unit
    rw [BasisChange] at k
    convert k using 1
    ext i j;by_cases g : i=j <;> simp [Matrix.one_apply,g]
  simp only [h]
  ext (⟨i,j⟩|x) (⟨k,l⟩|y) <;>
    simp [stack,Matrix.one_apply,Matrix.blockDiagonal_apply]
  by_cases a : j=l <;> by_cases b : i=k <;> simp [a,b]

end ClockNetwork.SpreadPair
