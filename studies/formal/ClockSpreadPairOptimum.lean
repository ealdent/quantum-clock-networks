import Formal.ClockSpreadPairAdvance

/-!
Optimize over clocks, generators, steps and joint detectors with one prescribed list of state eigenvalues. Both the orbital and measurement bounds are attained.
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

def limit (d : ℕ) (α : ℕ → ℝ) :=
  1/2 + CycleSpread.cube d α / (4 * Real.sqrt 3)

theorem exact_rate (p : ListOf d α) :
    FrameOrder.success (field d) (clock d α) step = limit d α := by
  have e := exact_cube d α
  have k : 0 ≤ CycleSpread.cube d α :=
    sum_nonneg fun _ h => pow_nonneg (CycleSpread.gap_nn p (mem_range.mp h)) _
  rw [FrameOrder.success,abs_of_nonneg (by linarith),limit,← e]
  ring

theorem upper (p : Profile A α) (F : Z → ℝ) (t : ℝ) :
    FrameOrder.success F A t ≤ limit (Fintype.card Z) α := by
  rw [FrameOrder.success,limit]
  apply add_le_add le_rfl
  have h := CycleSpread.clock p F t
  have r : 0 < Real.sqrt 3 := by positivity
  field_simp
  linarith

def available (d : ℕ) (α : ℕ → ℝ) :=
  {x : ℝ | ∃ (Z : Type) (_inst : Fintype Z) (A : Mat Z) (F : Z → ℝ) (s : ℝ)
    (T : Operator (CycleProbe.Three Z)), Fintype.card Z = d ∧ State A ∧
    Profile A α ∧ Effect T ∧ ∀ t U, BasisChange U → x ≤ FrameOrder.rate T F A s t U}

theorem maximum (p : ListOf d α) (q : ∑ i ∈ range d, α i = 1) :
    IsGreatest (available d α) (limit d α) := by
  constructor
  · have k := normalized p q
    obtain ⟨T,h,_,t⟩ := (FrameOrder.order k (field d) step).1
    refine ⟨Space d,inferInstance,clock d α,field d,step,T,card d,k,profile p,
      Storage.yes_effect h,fun r U g => ?_⟩
    rw [t _ _ g,exact_rate p]
  rintro x ⟨Z,f,A,F,s,T,rfl,h,g,v,t⟩
  obtain ⟨U,u,b⟩ := (FrameOrder.order h F s).2 T v 0
  exact (t 0 U u).trans (b.trans (upper g F s))

theorem sharp_product (p : ListOf d α) (q : ListOf d β) (r : ListOf d γ) :
    ∃ A B C : Mat (Space d), Profile A α ∧ Profile B β ∧ Profile C γ ∧
      4 * imag A B C = CycleSpread.spreadProduct d α β γ :=
  ⟨_,_,_,profile p,CycleSpread.shifted (profile q) _ _,CycleSpread.shifted (profile r) _ _,
    exact_product d α β γ⟩

end ClockNetwork.SpreadPair
