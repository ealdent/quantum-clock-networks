import Formal.ClockInterveneEmit

/-! A positive matrix supported on k selected rows can contribute
at most k times their diagonal mass to a coherent sum. This is the usual
multilevel coherence witness, without conditioning on success. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

variable {I X : Type} [Fintype I]

def mass (x : I → X) (ρ : Table X) := ∑ i, (ρ (x i) (x i)).re
def bright (x : I → X) (ρ : Table X) := ∑ i, ∑ j, (ρ (x i) (x j)).re

theorem mass_nonnegative (x : I → X) {ρ : Table X} (h : Positive ρ) :
    0 ≤ mass x ρ := sum_nonneg fun _ _ => diagonal _ h _

omit [Fintype I] in
theorem row_bound {ρ : Table X} (h : Positive ρ) (x : I → X) (s : Finset I) :
    (∑ i ∈ s, ∑ j ∈ s, (ρ (x i) (x j)).re) ≤
      (s.card : ℝ) * (∑ i ∈ s, (ρ (x i) (x i)).re) := by
  have t (i j : I) : (ρ (x i) (x j)).re ≤
      ((ρ (x i) (x i)).re + (ρ (x j) (x j)).re)/2 := by
    linarith [entry_bound h (x i) (x j),re_le_norm (ρ (x i) (x j))]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => t i j).trans_eq ?_
  simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  ring

theorem part_bound {ρ : Table X} (h : Positive ρ) (x : I → X) (s : Finset I)
    (z : ∀ i, i ∉ s → ∀ j, ρ (x i) (x j) = 0) {k : ℕ} (hk : s.card ≤ k) :
    bright x ρ ≤ (k : ℝ) * mass x ρ := by
  have d : (∑ i ∈ s, (ρ (x i) (x i)).re) = mass x ρ :=
    sum_subset (subset_univ s) (fun i _ hi => by rw [z i hi,zero_re])
  have a : (∑ i ∈ s, ∑ j ∈ s, (ρ (x i) (x j)).re) = bright x ρ := by
    unfold bright
    rw [← sum_subset (s₁ := s) (s₂ := univ) (subset_univ _)
      (f := fun i => ∑ j, (ρ (x i) (x j)).re) (fun i _ hi => by simp [z i hi])]
    refine sum_congr rfl fun i _ => sum_subset (subset_univ _) fun j _ hj => ?_
    rw [entry_symm h,z j hj,map_zero,zero_re]
  have b := row_bound h x s
  rw [a,d] at b
  exact b.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (mass_nonnegative x h))

theorem add_bound {D : Type} [Fintype D] (x : I → X) {ρ : Table X}
    (τ : D → Table X) (e : ∀ i j, ρ i j = ∑ u, τ u i j) {k : ℕ}
    (h : ∀ u, bright x (τ u) ≤ (k:ℝ) * mass x (τ u)) :
    bright x ρ ≤ (k:ℝ) * mass x ρ := by
  have a : bright x ρ = ∑ u, bright x (τ u) := by
    simp only [bright,e,re_sum]
    rw [sum_comm (s := (univ : Finset D))]
    exact sum_congr rfl fun _ _ => sum_comm
  have b : mass x ρ = ∑ u, mass x (τ u) := by
    simp only [mass,e,re_sum]
    exact sum_comm
  rw [a,b,mul_sum]
  exact sum_le_sum fun u _ => h u

end ClockNetwork.Intervene.Carrier
