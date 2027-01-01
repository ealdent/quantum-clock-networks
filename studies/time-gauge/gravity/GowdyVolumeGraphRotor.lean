import GowdyVolumeGraphRotorEdge

/-! # Uniform lower bound for every state of the finite rotor

The coefficient is N² min((ℏ/(2δ))²,exp(2b)δ²/3), independent of the
number m of field values once m≥3 and independent of the ψ mesh.
It is a lower bound for the positive wave contribution C, without any
vacuum energy subtraction.
-/
noncomputable section
namespace ADM.Gowdy.VolumeGraph
open VolumeRotor
open scoped InnerProductSpace
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 3000

variable {N m : ℕ} [NeZero N] [NeZero m] (δ η hbar b : ℝ)
local notation "A" => lattice N m δ η hbar

/-- Each of the N spatial edges controls the whole norm. The second factor
of N comes from the ratio of the outer 2π to the spatial spacing. -/
theorem rotor_lower (hN : 2 ≤ N) (hm : 3 ≤ m) (x : Space N m) :
    (N:ℝ)^2 * gap δ hbar b * ‖x‖^2 ≤ (⟪x,C A b x⟫_ℂ).re := by
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => rotor_edge δ η hbar b hN hm i x)
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,← Finset.mul_sum] at he
  have hh : spacing N * (N:ℝ) = 2*Real.pi := by
    simpa only [ZMod.card] using spacing_cover N
  rw [C_inner,← hh]
  linear_combination (N:ℝ) * he

theorem rotor_positive (hN : 2 ≤ N) (hm : 3 ≤ m) (hδ : δ ≠ 0) (hh : hbar ≠ 0)
    {x : Space N m} (hx : x ≠ 0) :
    0 < (⟪x,C A b x⟫_ℂ).re := by
  have hs := gap_pos δ hbar b hδ hh
  exact lt_of_lt_of_le (by positivity) (rotor_lower δ η hbar b hN hm x)

theorem rotor_physical_lower (hN : 2 ≤ N) (hm : 3 ≤ m) (x : fixed A) :
    (N:ℝ)^2 * gap δ hbar b * ‖x‖^2 ≤ (⟪x,(physical A).C b x⟫_ℂ).re := by
  change (N:ℝ)^2 * gap δ hbar b * ‖(x : Space N m)‖^2 ≤
    (⟪(x : Space N m),((physical A).C b x : Space N m)⟫_ℂ).re
  rw [physical_C]
  exact rotor_lower δ η hbar b hN hm x.val

theorem rotor_physical_positive (hN : 2 ≤ N) (hm : 3 ≤ m)
    (hδ : δ ≠ 0) (hh : hbar ≠ 0) {x : fixed A} (hx : x ≠ 0) :
    0 < (⟪x,(physical A).C b x⟫_ℂ).re := by
  have hs := gap_pos δ hbar b hδ hh
  exact lt_of_lt_of_le (by positivity) (rotor_physical_lower δ η hbar b hN hm x)

theorem rotor_uniform_lower (hN : 2 ≤ N) (hm : 3 ≤ m)
    (hδ : δ ≠ 0) (hh : hbar ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t, b ≤ t → ∀ x : fixed A,
      κ * ‖x‖^2 ≤ (⟪x,(physical A).C t x⟫_ℂ).re := by
  have hs := gap_pos δ hbar b hδ hh
  refine ⟨(N:ℝ)^2 * gap δ hbar b,by positivity,?_⟩
  intro t ht x
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (gap_mono δ hbar ht) (sq_nonneg _)) (sq_nonneg _)).trans
    (rotor_physical_lower δ η hbar t hN hm x)

#print axioms rotor_lower
#print axioms rotor_positive
#print axioms rotor_physical_lower
#print axioms rotor_physical_positive
#print axioms rotor_uniform_lower

end ADM.Gowdy.VolumeGraph
