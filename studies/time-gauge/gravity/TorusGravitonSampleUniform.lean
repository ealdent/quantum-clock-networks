import TorusGravitonSampleBound

/-! # Uniform calibration of a time-independent measurement family -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 950000
open AntiWick.Infinite (neutral End)
namespace Sample
variable {K : AntiWick.Infinite.End} {x : Hilbert} {n : ℕ} {T t ε y : ℝ}

variable {A : ℝ → End} {ψ : ℝ → ℝ → Hilbert} {N : ℝ → ℕ} {δ r : ℝ}

/-- A deterministic finite resolution for every h. -/
def resolution (h : ℝ) : ℕ := ⌊h⁻¹⌋₊ + 1

theorem resolution_pos (h : ℝ) : 0 < resolution h := Nat.succ_pos _

theorem resolution_limit : Tendsto resolution (𝓝[>] (0:ℝ)) atTop :=
  tendsto_atTop_mono (fun h => Nat.le_succ ⌊h⁻¹⌋₊)
    (tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero)

theorem resolution_cost {h : ℝ} (hh : 0 < h) : 1/(resolution h : ℝ) ≤ h := by
  have hp : 0 < (resolution h : ℝ) := by exact_mod_cast resolution_pos h
  have he : h⁻¹ < (resolution h : ℝ) := by
    simpa only [resolution,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one h⁻¹
  rw [div_le_iff₀ hp,mul_comm h]
  exact (inv_lt_iff_one_lt_mul₀ hh).mp he |>.le

/-- Input assumptions about the actual evolved physical states. No assumptions on
the states or operators at h = 0. -/
structure Prepared (T : ℝ) (A : ℝ → End) (ψ : ℝ → ℝ → Hilbert) : Prop where
  selfadjoint : ∀ h > 0, IsSelfAdjoint (A h)
  contraction : ∀ h > 0, ‖A h‖ ≤ 1
  unit : ∀ h > 0, ∀ t : ℝ, |t| ≤ T → ‖ψ h t‖ = 1
  accurate : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t : ℝ, |t| ≤ T →
    ‖A h (ψ h t) - (signal t : ℂ) • ψ h t‖ < ε

theorem Prepared.risk_small (p : Prepared T A ψ) (hN : Tendsto N (𝓝[>] (0:ℝ)) atTop)
    (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t : ℝ, |t| ≤ T → risk T (A h) (N h) (ψ h t) t < δ := by
  have hp : 0 < Real.cosh T ^ 4 := pow_pos (Real.cosh_pos _) _
  let a := δ/(Real.cosh T ^ 4)/2
  have ha : 0 < a := by unfold a; positivity
  have hlim := tendsto_one_div_atTop_nhds_zero_nat.comp hN
  filter_upwards [self_mem_nhdsWithin,hN.eventually (eventually_gt_atTop 0),
    hlim.eventually (gt_mem_nhds ha),
    p.accurate _ (Real.sqrt_pos.mpr ha)] with h hh hn he hr t ht
  have hsm := pow_lt_pow_left₀ (hr t ht) (norm_nonneg _) (show 2 ≠ (0:ℕ) by decide)
  rw [Real.sq_sqrt ha.le] at hsm
  refine (risk_bound (p.selfadjoint h hh) (p.contraction h hh) hn (p.unit h hh t ht) ht).trans_lt ?_
  rw [← lt_div_iff₀' hp]
  exact (add_lt_add hsm he).trans_eq (add_halves _)

theorem Prepared.failure_small (p : Prepared T A ψ) (hN : Tendsto N (𝓝[>] (0:ℝ)) atTop)
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t : ℝ, |t| ≤ T → failure T (A h) (N h) (ψ h t) t ε < δ := by
  have he := sq_pos_of_pos hε
  filter_upwards [self_mem_nhdsWithin,p.risk_small hN (mul_pos he hδ)] with h hh hs t ht
  apply (mul_lt_mul_iff_right₀ he).mp
  exact (chebyshev (p.selfadjoint h hh) (p.contraction h hh) T _ _ t hε).trans_lt (hs t ht)

theorem Prepared.failure_uniform (p : Prepared T A ψ) (hN : Tendsto N (𝓝[>] (0:ℝ)) atTop)
    (hε : 0 < ε) :
    TendstoUniformlyOn (fun h t => failure T (A h) (N h) (ψ h t) t ε)
      (fun _ => 0) (𝓝[>] (0:ℝ)) (Set.Icc (-T) T) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  filter_upwards [self_mem_nhdsWithin,p.failure_small hN hε hδ] with h hh he t ht
  have hp : 0 ≤ failure T (A h) (N h) (ψ h t) t ε :=
    (event_range (p.selfadjoint h hh) (p.contraction h hh) _ _ _).1
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg hp]
  exact he t (abs_le.mpr ht)

#print axioms resolution_cost
#print axioms Prepared.risk_small
#print axioms Prepared.failure_uniform

end Sample
end ADM.Quantum.Osgood.Pair
