import Formal.ClockExchangeLimitCoincidence

/-!
Normalize the weight and identify admissible choices of m. The occupied dimension alone is always valid. The purity-to-diagonal ratio can be smaller.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeLimit
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I]
variable {ρ σ : Mat Z} {F H : Z → ℝ} {m n d r : ℕ} {s t : ℝ} {i j : Z}


theorem scale (h : State ρ) :
    0 < diagonalMass ρ ∧ diagonalMass ρ ≤ purity ρ ∧ purity ρ ≤ 1 := by
  obtain ⟨i,a⟩ := Frozen.some_live h
  have s := QuadraticLadder.purity_bound h (fun _ => 0) 0
  refine ⟨?_,(le_add_of_nonneg_left (ExchangeRead.nonnegative _ _ _)).trans s,?_⟩
  · refine sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,?_⟩
    rw [(Frozen.diagonal h i).1,Complex.norm_real,Real.norm_eq_abs]
    positivity
  simpa only [purity,h.normalized,Complex.one_re,mul_one] using
    (ProgramPacking.trace_product h.positive h.positive).2

def occupied (ρ : Mat Z) := univ.filter (fun i => 0 < Frozen.pop ρ i)

theorem count (h : State ρ) :
    0 < (occupied ρ).card ∧ purity ρ ≤ ((occupied ρ).card:ℝ)*diagonalMass ρ := by
  obtain ⟨i,a⟩ := Frozen.some_live h
  refine ⟨card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,a⟩⟩,(scale h).2.2.trans ?_⟩
  have q : ∑ j ∈ occupied ρ, Frozen.pop ρ j = 1 := by
    rw [← Frozen.total h]
    exact sum_subset (filter_subset _ _) fun j hj l =>
      ((not_lt.mp (fun y => l (mem_filter.mpr ⟨hj,y⟩)))).antisymm (Frozen.diagonal h j).2
  have b : ∑ j ∈ occupied ρ, Frozen.pop ρ j ^ 2 ≤ diagonalMass ρ := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg
      (f:=fun j => Frozen.pop ρ j ^ 2) (subset_univ _) (fun _ _ _ => sq_nonneg _))
    refine sum_le_sum fun j _ => ?_
    rw [(Frozen.diagonal h j).1,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have v := sum_mul_sq_le_sq_mul_sq (occupied ρ) (fun _ => (1:ℝ)) (Frozen.pop ρ)
  simp only [one_mul,q,one_pow,sum_const,nsmul_eq_mul,mul_one] at v
  exact v.trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))

theorem admissible (h : State ρ) (F : Z → ℝ) (s : ℝ)
    (u : purity ρ ≤ (m:ℝ)*diagonalMass ρ) :
    PhaseCircle.Admissible m (mass ρ) (gap F s) := by
  refine ⟨fun _ => sq_nonneg _,fun k _ _ => moments h F s k,?_⟩
  rw [total h]
  exact u.trans (mul_le_mul_of_nonneg_left (minimum F ρ s) (Nat.cast_nonneg _))

end ClockNetwork.ExchangeLimit
