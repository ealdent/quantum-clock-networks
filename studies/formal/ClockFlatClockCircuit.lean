import Formal.ClockFlatClockState

/-!
Every vector in the range sums to zero over S. For
any omitted coordinate, assign it the negative sum of
the others. All remaining values can then be realized.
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

theorem balance (b : 2 ≤ S.card) (u : Z → ℂ) : ∑ i ∈ S, op (state S) u i = 0 := by
  have c : (S.card : ℂ) ≠ 0 := by exact_mod_cast (show S.card ≠ 0 by omega)
  simp only [act,← mul_sum]
  have p : ∑ i ∈ S, op (plane S) u i = ∑ i ∈ S, (u i - (S.card : ℂ)⁻¹ * ∑ j ∈ S, u j) :=
    sum_congr rfl fun _ a => project a u
  rw [p,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ c,
    one_mul,sub_self,mul_zero]

theorem dependent (b : 2 ≤ S.card) : ¬ Covers (state S) S := by
  intro g
  obtain ⟨u,a⟩ := g (fun _ => 1)
  have c : (S.card : ℂ) ≠ 0 := by exact_mod_cast (show S.card ≠ 0 by omega)
  have h := balance b u
  rw [sum_congr rfl a,sum_const,nsmul_eq_mul,mul_one] at h
  exact c h

theorem deletion (b : 2 ≤ S.card) (p : i ∈ S) : Covers (state S) (S.erase i) := by
  intro v
  let w := v - (∑ k ∈ S, v k) • Meter.ket i
  have a : ∑ k ∈ S, w k = 0 := by
    simp only [w,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Meter.ket,sum_sub_distrib,← mul_sum,
      sum_ite_eq,if_pos p,mul_one,sub_self]
  refine ⟨((S.card : ℂ)-1) • w,fun k q => ?_⟩
  rw [map_smul,Pi.smul_apply,smul_eq_mul,act,project (mem_of_mem_erase q),a,
    mul_zero,sub_zero,← mul_assoc,mul_inv_cancel₀ (den b),one_mul]
  simp [w,Meter.ket,Ne.symm (ne_of_mem_erase q)]

theorem only_relation (b : 2 ≤ S.card) : Circuit (state S) S :=
  ⟨dependent b,fun _ p => deletion b p⟩

theorem rank (b : 2 ≤ S.card) : (state S).rank + 1 = S.card := by
  have r : (state S).rank ≤ (rows (state S) S).rank := by
    rw [Matrix.rank_eq_finrank_span_row,Matrix.rank_eq_finrank_span_row]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases p : i ∈ S
    · exact Submodule.subset_span ⟨⟨i,p⟩,rfl⟩
    have z : (state S).row i = 0 := funext (row_zero p)
    rw [z]
    exact Submodule.zero_mem _
  have g := CircuitRead.rank (only_relation b)
  omega

end ClockNetwork.FlatClock
