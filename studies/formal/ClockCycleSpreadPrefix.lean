import Formal.ClockCycleSpreadSum

/-!
Resolve a diagonal matrix as the sum of successive eigenvalue drops times prefix projections. Ties and zero eigenvalues require no special choices.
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
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
variable {U : Mat Z} {e : Z ≃ Fin d}

def diagonal (e : Z ≃ Fin d) (α : ℕ → ℝ) :=
  Matrix.diagonal fun i => (α (e i).val : ℂ)

def prefixAt (e : Z ≃ Fin d) (j : ℕ) : Mat Z :=
  Matrix.diagonal fun i => if (e i).val ≤ j then 1 else 0

def Profile (A : Mat Z) (α : ℕ → ℝ) :=
  ∃ (d : ℕ) (e : Z ≃ Fin d) (U : Mat Z), ListOf d α ∧ BasisChange U ∧
    A = changeBasis U (diagonal e α)

theorem prefix_proj (e : Z ≃ Fin d) (j : ℕ) : Proj (prefixAt e j) := by
  unfold prefixAt Proj Matrix.IsHermitian
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  constructor <;> congr 1 <;> funext i <;> by_cases h : (e i).val ≤ j <;> simp [h]

theorem prefix_count (e : Z ≃ Fin d) (p : j < d) :
    (prefixAt e j).trace.re = ((j+1:ℕ):ℝ) := by
  let f := fun i : ℕ => if i ≤ j then (1:ℂ) else 0
  have t : (range d).filter (fun i => i ≤ j) = range (j+1) := by
    ext i;simp only [mem_filter,mem_range];omega
  rw [prefixAt,Matrix.trace_diagonal]
  change (∑ i, f (e i).val).re = _
  rw [e.sum_comp (fun i => f i.val),Fin.sum_univ_eq_sum_range]
  unfold f
  rw [sum_boole,t,card_range,Complex.natCast_re]

omit [Fintype Z] in
theorem prefix_sum (p : ListOf d α) (e : Z ≃ Fin d) :
    diagonal e α = ∑ j ∈ range d, dropAt α j • prefixAt e j := by
  ext i k
  by_cases h : i=k
  · subst k
    have r : (range d).filter (fun j => (e i).val ≤ j) = Ico (e i).val d := by
      ext l;simp [and_comm]
    simp only [Matrix.sum_apply,Matrix.smul_apply,diagonal,prefixAt,Matrix.diagonal_apply_eq,
      Complex.real_smul,mul_ite,mul_one,mul_zero]
    rw [← sum_filter,r,← Complex.ofReal_sum,telescope α (e i).isLt.le,p.end_zero,sub_zero]
  simp [diagonal,prefixAt,Matrix.sum_apply,Matrix.diagonal_apply_ne _ h]

end ClockNetwork.CycleSpread
