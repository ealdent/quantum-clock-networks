import GowdyOrbitPackOverlap

/-! # Identification on each orbit and asymptotic separation of different orbits -/
noncomputable section
namespace ADM.Gowdy.OrbitPack
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
open Real (exp)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2900
set_option maxRecDepth 3200

/-- Data related by one spatial translation give the very same physical vector. -/
theorem prepared_of_zero_distance {S : Finset ℕ} {X Y X' Y' : ℕ → ℝ} {θ : ℝ}
    (h : distanceSq S X Y X' Y' θ = 0) (r : ℝ) :
    prepared S X Y r = prepared S X' Y' r := by
  have hi : input S X Y r = shift θ (input S X' Y' r) := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq (𝕜 := ℂ), gram, h, mul_zero, Real.exp_zero, Complex.ofReal_one,
      input_unit, LinearIsometryEquiv.norm_map, input_unit]
    norm_num
  have hp : projection S X Y r = projection S X' Y' r := by
    rw [projection_eq, projection_eq, hi]
    apply ext_inner_right ℂ
    intro v
    rw [Submodule.inner_orthogonalProjection_eq_of_mem_right,
      Submodule.inner_orthogonalProjection_eq_of_mem_right]
    have hv := (shift θ).inner_map_map (input S X' Y' r) v.val
    rw [v.property θ] at hv
    exact hv
  simp only [prepared, weight, hp]

theorem envelope_zero (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun r : ℝ => (exp (-r^2 * ε / 4) * (r / reserve C))^2) atTop (𝓝 0) := by
  let b := ε/2
  have hb : 0 < b := by unfold b; positivity
  have hx : Tendsto (fun r : ℝ => b * r^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop hb
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hx).div_const
    (b * (reserve C)^2)
  rw [zero_div] at ht
  apply ht.congr
  intro r
  simp only [Function.comp_apply, pow_one, mul_pow]
  rw [sq (exp _), ← Real.exp_add, show -r^2 * ε / 4 + -r^2 * ε / 4 = -(b * r^2) by
    unfold b
    ring]
  have hc := reserve_pos C
  field_simp

/-- The cutoff and both sets of labels may all vary with the preparation scale. -/
theorem overlap_limit {ι : Type*} {l : Filter ι} {S : ι → Finset ℕ}
    {X Y X' Y' : ι → ℕ → ℝ} {r : ι → ℝ} {C ε : ℝ}
    (hr : Tendsto r l atTop) (hc : ∀ᶠ i in l, budget (S i) (X i) (Y i) ≤ C)
    (hc' : ∀ᶠ i in l, budget (S i) (X' i) (Y' i) ≤ C)
    (hε : 0 < ε) (hsep : ∀ᶠ i in l, ∀ θ, ε ≤ distanceSq (S i) (X i) (Y i) (X' i) (Y' i) θ) :
    Tendsto (fun i => ‖⟪prepared (S i) (X i) (Y i) (r i),
      prepared (S i) (X' i) (Y' i) (r i)⟫_ℂ‖^2) l (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ ((envelope_zero C hε).comp hr)
  filter_upwards [hr.eventually (eventually_ge_atTop 1), hc, hc', hsep] with i hi h₁ h₂ hs
  exact overlap_le hi h₁ h₂ hs

#print axioms prepared_of_zero_distance
#print axioms envelope_zero
#print axioms overlap_limit
end ADM.Gowdy.OrbitPack
