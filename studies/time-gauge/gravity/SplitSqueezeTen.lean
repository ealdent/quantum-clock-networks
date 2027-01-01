import SplitSqueezeTenCov

/-! # A degree-ten lower bound at arbitrarily high density -/
noncomputable section
namespace ADM.Split.Squeeze
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat FlatPair
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A


/-- The degree-ten contribution to the full squared norm is exact. -/
theorem ten_term (n : ℕ) (d r : ℝ) :
    ‖(d:ℂ)^10‖^2 * ‖Finite.embed (∑ x, (band n r 10 x).wick (Fock n) 1)‖^2 =
      (kineticCost n d r * (d^2 * count n)^4)^2 * (Moment.V / 2^10) := by
  rw [band_ten_norm_sq, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    ← pow_mul, Nat.mul_comm, pow_mul, sq_abs, kineticCost]
  ring

theorem ten_floor (n : ℕ) (d r : ℝ) :
    Real.sqrt (Moment.V / 2^10) * (kineticCost n d r * (d^2 * count n)^4) ≤
      ‖Finite.embed (state n d r)‖ := by
  have hv := Moment.V_pos
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm, ← ten_term, state_norm_sq]
  exact single_le_sum (f := fun k => ‖(d:ℂ)^k‖^2 *
    ‖Finite.embed (∑ x, (band n r k x).wick (Fock n) 1)‖^2)
    (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (show 10 ∈ Ico 2 11 by decide)

theorem ten_floor_scalar (n : ℕ) (d r : ℝ) (c : ℂ) :
    Real.sqrt (Moment.V / 2^10) * (kineticCost n d r * (d^2 * count n)^4) ≤
      ‖Finite.embed (state n d r - c • (1 : Repeat.State))‖ := by
  apply (ten_floor n d r).trans
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [corrected_norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem ten_bound_all :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (d r : ℝ) (c : ℂ),
      kineticCost n d r * (d^2 * count n)^4 ≤
        B * ‖Finite.embed (state n d r - c • (1 : Repeat.State))‖ := by
  have hv := Moment.V_pos
  have hp : 0 < Real.sqrt (Moment.V / 2^10) := by positivity
  exact ⟨_, inv_pos.mpr hp, fun n d r c => (le_inv_mul_iff₀ hp).mpr (ten_floor_scalar n d r c)⟩

theorem ten_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ (j : ℕ) (d r : ℝ),
      kineticCost (W.index j) d r * (d^2 * count (W.index j))^4 ≤
        B * ‖Finite.embed (state (W.index j) d r)‖ := by
  obtain ⟨B, hb, h⟩ := ten_bound_all
  exact ⟨B, hb, fun j d r => by simpa only [zero_smul, sub_zero] using h (W.index j) d r 0⟩

#print axioms ten_term
#print axioms ten_floor
#print axioms ten_floor_scalar
#print axioms ten_bound_all
#print axioms ten_bound

end ADM.Split.Squeeze
