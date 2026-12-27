import Formal.ClockSpreadPairClock

/-!
All pairs use a single generator with levels zero and one. The middle eigenvalue, when present, contributes only a real term to the cyclic trace.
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

theorem motion (d : ℕ) (α : ℕ → ℝ) (t : ℝ) :
    shifted (field d) (clock d α) t =
      stack (fun i => shifted energy (bands d α i) t) (middle d α) := by
  ext (⟨i,j⟩|x) (⟨k,l⟩|y)
  · by_cases p : j=l <;> simp [ExchangeRead.entry,ExchangeRead.angle,clock,stack,field,
      Matrix.blockDiagonal_apply,p]
  · simp [ExchangeRead.entry,clock,stack]
  · simp [ExchangeRead.entry,clock,stack]
  simp [ExchangeRead.entry,ExchangeRead.angle,clock,stack,field,ToneRead.spin,rotation]

theorem still (d : ℕ) (α β γ : ℕ → ℝ) :
    imag (middle d α) (middle d β) (middle d γ) = 0 := by
  simp [CycleSpread.imag,middle,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,
    Complex.mul_im]

theorem exact_product (d : ℕ) (α β γ : ℕ → ℝ) :
    4 * imag (clock d α) (shifted (field d) (clock d β) step)
      (shifted (field d) (clock d γ) (2*step)) = CycleSpread.spreadProduct d α β γ := by
  rw [motion,motion,clock,CycleSpread.imag,product,product,total,Complex.add_im,
    show (middle d α * middle d β * middle d γ).trace.im = 0 from still d α β γ,add_zero,
    Complex.im_sum,mul_sum,CycleSpread.spreadProduct,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  change 4 * imag _ _ _ = _
  rw [bands,bands,bands,block,CycleSpread.gapAt,CycleSpread.gapAt,CycleSpread.gapAt]
  ring

theorem exact_cube (d : ℕ) (α : ℕ → ℝ) :
    4 * (FrameOrder.mark (field d) (clock d α) step).im = CycleSpread.cube d α :=
  (exact_product d α α α).trans (CycleSpread.identical d α)

end ClockNetwork.SpreadPair
