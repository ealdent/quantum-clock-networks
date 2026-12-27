import Formal.ClockSpreadPairStack

/-!
Every requested spectrum is realized by a single unitary change of basis applied to the sorted populations.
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

def clock (d : ℕ) (α : ℕ → ℝ) := stack (bands d α) (middle d α)

theorem source (d : ℕ) (α : ℕ → ℝ) :
    CycleSpread.diagonal (arrange d) α = stack (spectrum d α) (middle d α) := by
  ext (⟨i,j⟩|x) (⟨k,l⟩|y)
  · by_cases p : j=l
    · subst l
      fin_cases i <;> fin_cases k <;>
        simp [CycleSpread.diagonal,arrange,label,stack,
          spectrum,seed]
    simp [CycleSpread.diagonal,stack,Matrix.blockDiagonal_apply,p]
  · simp [CycleSpread.diagonal,stack]
  · simp [CycleSpread.diagonal,stack]
  simp [CycleSpread.diagonal,Matrix.diagonal_apply,arrange,label,stack,middle]

theorem profile (p : ListOf d α) : Profile (clock d α) α := by
  refine ⟨d,arrange d,build d,p,unitary d,?_⟩
  rw [source,changeBasis,build,adjoint,product,product,Matrix.conjTranspose_one,
    one_mul,mul_one,clock]
  congr 1
  funext i
  exact (realize _ _).symm

theorem mass_trace {e : Z ≃ Fin d} (α : ℕ → ℝ) :
    (CycleSpread.diagonal e α).trace = ↑(∑ i ∈ range d, α i) := by
  rw [CycleSpread.diagonal,Matrix.trace_diagonal,e.sum_comp (fun i => (α i.val:ℂ)),
    Fin.sum_univ_eq_sum_range (fun i => (α i:ℂ)) d,Complex.ofReal_sum]

theorem positive (p : ListOf d α) (e : Z ≃ Fin d) :
    (CycleSpread.diagonal e α).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  have h : 0 ≤ α (e i).val := p.end_zero ▸ p.ordered (e i).val d (e i).isLt.le le_rfl
  exact Complex.nonneg_iff.mpr ⟨h,rfl⟩

theorem given {U : Mat Z} (p : ListOf d α) (q : ∑ i ∈ range d, α i = 1)
    (e : Z ≃ Fin d) (b : BasisChange U) : State (changeBasis U (CycleSpread.diagonal e α)) := by
  rw [changeBasis]
  refine ⟨(positive p e).mul_mul_conjTranspose_same U,?_⟩
  rw [Matrix.trace_mul_cycle,show U.conjTranspose*U = 1 from b,one_mul,mass_trace,
    q,Complex.ofReal_one]

theorem normalized (p : ListOf d α) (q : ∑ i ∈ range d, α i = 1) : State (clock d α) := by
  obtain ⟨n,e,U,_,b,r⟩ := profile p
  have t := CycleSpread.cardinal e
  rw [card] at t
  subst n
  rw [r]
  exact given p q e b

end ClockNetwork.SpreadPair
