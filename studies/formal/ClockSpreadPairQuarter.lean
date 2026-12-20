import Formal.ClockSpreadPairFlat

/-!
For any three density matrices the imaginary part is at most one quarter. A two-level pure clock is enough to meet this value.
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

def UnitList (d : ℕ) (α : ℕ → ℝ) :=
  ListOf d α ∧ ∑ i ∈ range d, α i = 1

theorem list (p : State A) (q : Profile A α) : UnitList (Fintype.card Z) α := by
  obtain ⟨n,e,U,h,g,t⟩ := q
  have k := p.normalized
  rw [t,changeBasis,Matrix.trace_mul_cycle,show U.conjTranspose * U = 1 from g,one_mul,
    mass_trace] at k
  rw [CycleSpread.cardinal e]
  exact ⟨h,Complex.ofReal_injective (k.trans Complex.ofReal_one.symm)⟩

theorem nonnegative (q : ListOf d α) (h : i < d) : 0 ≤ α i :=
  q.end_zero ▸ q.ordered _ _ h.le le_rfl

theorem smaller (q : ListOf d α) (h : i < d/2) : CycleSpread.gapAt d α i ≤ α i :=
  sub_le_self _ (nonnegative q (by omega))

theorem at_most (p : UnitList d α) (h : i < d/2) : CycleSpread.gapAt d α i ≤ 1 :=
  (smaller p.1 h).trans ((single_le_sum (f:=α) (fun _ g => nonnegative p.1 (mem_range.mp g))
    (mem_range.mpr (show i < d by omega))).trans_eq p.2)

theorem unit_bound (p : UnitList d α) (q : UnitList d β) (r : UnitList d γ) :
    CycleSpread.spreadProduct d α β γ ≤ 1 := by
  apply le_trans _ (show ∑ i ∈ range (d/2), α i ≤ 1 from
    (sum_le_sum_of_subset_of_nonneg (range_mono (show d/2 ≤ d by omega))
      (fun _ g _ => nonnegative p.1 (mem_range.mp g))).trans_eq p.2)
  apply sum_le_sum
  intro i e
  have h := mem_range.mp e
  have a := CycleSpread.gap_nn p.1 h
  exact (mul_le_of_le_one_right (mul_nonneg a (CycleSpread.gap_nn q.1 h))
    (at_most r h)).trans ((mul_le_of_le_one_right a (at_most q h)).trans (smaller p.1 h))

theorem quarter (p : State A) (q : State B) (r : State C) :
    |imag A B C| ≤ 1/4 := by
  have t := (CycleSpread.universal p.positive q.positive r.positive).trans
    (unit_bound (list p (CycleSpread.profile p.positive))
      (list q (CycleSpread.profile q.positive)) (list r (CycleSpread.profile r.positive)))
  linarith

theorem pure_clock (h : 2 ≤ d) : IsGreatest (available d (uniform 1))
    (1/2 + 1/(4*Real.sqrt 3)) := by
  have k := flat (r:=1) (by decide) (show 1 ≤ d by omega)
  rw [min_eq_left (show 1 ≤ d-1 by omega)] at k
  simpa only [Nat.cast_one,one_pow,mul_one] using k

end ClockNetwork.SpreadPair
