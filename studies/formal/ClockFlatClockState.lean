import Formal.ClockFlatClockPlane

/-!
Use the normalized projection on the zero-sum subspace.
Every selected label has equal population. Entries outside
the selected block vanish.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FlatClock
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

def state (S : Finset Z) : Mat Z := ((S.card : ℝ) - 1)⁻¹ • plane S

omit [Fintype Z] in
theorem real_pos (b : 2 ≤ S.card) : 0 < (S.card : ℝ) - 1 :=
  sub_pos.mpr (by exact_mod_cast (show 1 < S.card from b))

omit [Fintype Z] in
theorem den (b : 2 ≤ S.card) : (S.card : ℂ) - 1 ≠ 0 :=
  sub_ne_zero.mpr (by exact_mod_cast (show S.card ≠ 1 by omega))

omit [Fintype Z] in
theorem value (S : Finset Z) (i j : Z) :
    state S i j = ((S.card : ℂ) - 1)⁻¹ * plane S i j := by
  simp only [state,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_sub,
    Complex.ofReal_natCast,Complex.ofReal_one]

omit [Fintype Z] in
theorem row_zero (a : i ∉ S) (j : Z) : state S i j = 0 := by
  rw [value,outside a,mul_zero]

omit [Fintype Z] in
theorem col_zero (a : j ∉ S) (i : Z) : state S i j = 0 := by
  simp [value,plane,a]

omit [Fintype Z] in
theorem diagonal (b : 2 ≤ S.card) (p : i ∈ S) : state S i i = (S.card : ℂ)⁻¹ := by
  have c : (S.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨i,p⟩).ne'
  rw [value,inside p p,if_pos rfl]
  have a := den b
  field_simp

theorem source (b : 2 ≤ S.card) : State (state S) := by
  refine ⟨(psd S).smul (inv_nonneg.mpr (real_pos b).le),?_⟩
  have c : (S.card : ℂ) ≠ 0 := by exact_mod_cast (show S.card ≠ 0 by omega)
  change ∑ i, state S i i = 1
  rw [← sum_subset (subset_univ S) (fun i _ p => row_zero p i),
    sum_congr rfl (fun _ p => diagonal b p),sum_const,nsmul_eq_mul,mul_inv_cancel₀ c]

theorem act (S : Finset Z) (v : Z → ℂ) (i : Z) :
    op (state S) v i = ((S.card : ℂ)-1)⁻¹ * op (plane S) v i := by
  simp only [BinarySign.apply,value,mul_sum,mul_assoc]

omit [Fintype Z] in
theorem fixed (h : ∀ i ∈ S, ∀ j ∈ S, H i = H j) : ExchangeRead.Stationary H (state S) := by
  intro i j p
  exact h i (Classical.byContradiction fun e => p (row_zero e j)) j (Classical.byContradiction fun e => p (col_zero e i))

end ClockNetwork.FlatClock
