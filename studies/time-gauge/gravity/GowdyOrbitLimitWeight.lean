import GowdyOrbitLimitGram

/-! # Normalization and uniform physical overlap bounds in the infinite sector -/
noncomputable section
namespace ADM.Gowdy.OrbitLimit
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
open Real (exp)
open OrbitPack (budget reserve reserve_pos)
open Beam (circumference circumference_pos)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2900
set_option maxRecDepth 3200

variable {X Y X' Y' : ℕ → ℝ} {C ε r : ℝ}

theorem normalize_tendsto {ι : Type*} {l : Filter ι} {S : ι → Finset ℕ}
    (hs : Summable (fun i => X i ^ 2 + Y i ^ 2)) (r : ℝ)
    (hp : Tendsto (fun n => OrbitPack.projection (S n) X Y r) l (𝓝 (projection X Y r))) :
    Tendsto (fun n => OrbitPack.prepared (S n) X Y r) l (𝓝 (prepared X Y r)) := by
  have hw : Tendsto (fun n => (OrbitPack.weight (S n) X Y r : ℂ)) l (𝓝 (weight X Y r : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hp.norm
  rw [prepared, if_neg (weight_pos hs r).ne']
  refine ((hw.inv₀ (Complex.ofReal_ne_zero.mpr (weight_pos hs r).ne')).smul hp).congr ?_
  intro n
  rw [OrbitPack.prepared, if_neg (OrbitPack.weight_pos _ _ _ _).ne']

theorem prepared_tendsto (hs : Summable (fun i => X i ^ 2 + Y i ^ 2)) (r : ℝ) :
    Tendsto (fun n => OrbitPack.prepared (Finset.range n) X Y r) atTop
      (𝓝 (prepared X Y r)) :=
  normalize_tendsto hs r (projection_tendsto hs r)

theorem prepared_inner (hs : Summable (fun i => X i ^ 2 + Y i ^ 2))
    (ht : Summable (fun i => X' i ^ 2 + Y' i ^ 2)) (r : ℝ) :
    ⟪prepared X Y r, prepared X' Y' r⟫_ℂ =
      ((((∫ θ in (0:ℝ)..circumference, exp (-r^2 / 4 * distanceSq X Y X' Y' θ)) /
        circumference) / (weight X Y r * weight X' Y' r) : ℝ) : ℂ) := by
  rw [prepared, prepared, if_neg (weight_pos hs r).ne', if_neg (weight_pos ht r).ne',
    inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal, cross hs ht,
    Complex.ofReal_div _ (weight X Y r * weight X' Y' r), Complex.ofReal_mul]
  ring

theorem summable_of_budget (hc : ∀ S, budget S X Y ≤ C) :
    Summable (fun i => X i ^ 2 + Y i ^ 2) := by
  refine summable_of_sum_le (fun i => by positivity) (c := C) fun S => ?_
  refine le_trans ?_ (hc S)
  unfold OrbitPack.budget
  refine Finset.sum_le_sum fun i _ => ?_
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (freq_ge i))

theorem weight_lower (hr : 1 ≤ r) (hc : ∀ S, budget S X Y ≤ C) :
    reserve C / r ≤ weight X Y r ^ 2 :=
  ge_of_tendsto ((weight_tendsto (summable_of_budget hc) r).pow 2)
    (Eventually.of_forall fun n => OrbitPack.weight_lower hr (hc (Finset.range n)))

theorem overlap_le (hr : 1 ≤ r) (hc : ∀ S, budget S X Y ≤ C)
    (hc' : ∀ S, budget S X' Y' ≤ C)
    (hsep : ∀ᶠ n in atTop, ∀ θ, ε ≤ OrbitPack.distanceSq (Finset.range n) X Y X' Y' θ) :
    ‖⟪prepared X Y r, prepared X' Y' r⟫_ℂ‖^2 ≤ (exp (-r^2 * ε / 4) * (r / reserve C))^2 := by
  have hi := prepared_tendsto (summable_of_budget hc) r
  have hj := prepared_tendsto (summable_of_budget hc') r
  refine le_of_tendsto ((hi.inner (𝕜 := ℂ) hj).norm.pow 2) ?_
  filter_upwards [hsep] with n hn
  exact OrbitPack.overlap_le hr (hc _) (hc' _) hn

/-- The infinite projected states become asymptotically orthogonal for
uniformly separated cutoff orbits under a common finite budget. -/
theorem overlap_limit (hc : ∀ S, budget S X Y ≤ C) (hc' : ∀ S, budget S X' Y' ≤ C)
    (hε : 0 < ε)
    (hsep : ∀ᶠ n in atTop, ∀ θ, ε ≤ OrbitPack.distanceSq (Finset.range n) X Y X' Y' θ) :
    Tendsto (fun t : ℝ => ‖⟪prepared X Y t, prepared X' Y' t⟫_ℂ‖^2) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_
    (OrbitPack.envelope_zero C hε)
  filter_upwards [eventually_ge_atTop 1] with t ht
  exact overlap_le ht hc hc' hsep

#print axioms normalize_tendsto
#print axioms prepared_tendsto
#print axioms prepared_inner
#print axioms summable_of_budget
#print axioms weight_lower
#print axioms overlap_le
#print axioms overlap_limit
end ADM.Gowdy.OrbitLimit
