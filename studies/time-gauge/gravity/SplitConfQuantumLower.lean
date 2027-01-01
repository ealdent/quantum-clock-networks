import SplitConfQuantumWeak

/-! # Limiting coefficient and a uniform positive lower bound -/
noncomputable section
namespace ADM.Split.FlatPair.Conformal
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

variable {n : ℕ}

/-- The limiting response per unit of the flat fluctuation scale. -/
def amplitude (w f : R) := prefactor * Real.sqrt (avg ((f * w^6)^2))

variable {w f : R}

theorem amplitude_pos (hw : ∀ x, 0 < eval x w) (hf : f ≠ 0) : 0 < amplitude w f :=
  mul_pos prefactor_pos (Real.sqrt_pos.mpr (detector_pos hw hf))

theorem coefficient_limit (hw : ∀ x, 0 < eval x w) (hf : f ≠ 0) :
    Tendsto (coefficient w f) atTop (𝓝 (amplitude w f)) := by
  have hp := detector_pos hw hf
  have hs := Real.sqrt_pos.mpr hp
  have he := ((normMean_limit (f * w^6)).sqrt.inv₀ hs.ne').mul
    ((crossMean_self_limit w f).const_mul (prefactor / 2))
  have hm : (Real.sqrt (avg ((f * w^6)^2)))⁻¹ *
      (prefactor / 2 * (2 * avg ((f * w^6)^2))) = amplitude w f := by
    apply mul_left_cancel₀ hs.ne'
    rw [mul_inv_cancel_left₀ hs.ne', amplitude]
    linear_combination -prefactor * (Real.sq_sqrt hp.le)
  rw [hm] at he
  exact he

/-- The threshold is independent of the momentum, the width and the
counterterm, even when the latter is a general Hilbert vector. -/
theorem response_floor (hw : ∀ x, 0 < eval x w) (hf : f ≠ 0) :
    ∀ᶠ n in atTop, ∀ (z : Raw n) (d : ℝ) (b : Finite.Space),
      AtMetric w z → Silent n b →
      amplitude w f / 2 * cost n d ≤
        ‖⟪unit (f * w^6) n, Finite.embed (displaced f z d 1) - b⟫_ℂ‖ := by
  filter_upwards [eventually_ge_atTop 20,
    (coefficient_limit hw hf).eventually (lt_mem_nhds (half_lt_self (amplitude_pos hw hf)))]
    with n hn he z d b hz hb
  rw [unit_response hn hz f d hb, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right he.le (cost_nonneg n d)).trans (le_abs_self _)

theorem lower_raw (hw : ∀ x, 0 < eval x w) (hf : f ≠ 0) :
    ∀ᶠ n in atTop, ∀ (z : Raw n) (d : ℝ) (b : Finite.Space),
      AtMetric w z → Silent n b →
      amplitude w f / 2 * cost n d ≤ ‖Finite.embed (displaced f z d 1) - b‖ := by
  filter_upwards [response_floor hw hf, unit_eventually (detector_pos hw hf)] with n he hu z d b hz hb
  exact (he z d b hz hb).trans ((norm_inner_le_norm _ _).trans_eq (by rw [hu, one_mul]))

theorem lower_for (hw : ∀ x, 0 < eval x w) (hf : f ≠ 0) :
    ∀ᶠ n in atTop, ∀ (p : Cell n → Tensor ℝ) (d : ℝ) (b : Repeat.State),
      (∀ x : Cell n, Grid.gram (packet x) b = 0) →
      amplitude w f / 2 * cost n d ≤ ‖Finite.embed (column w f p d - b)‖ := by
  filter_upwards [lower_raw hw hf] with n he p d b hb
  rw [map_sub]
  exact he _ d _ (atMetric_conformal w p) (silent_of_gram hb)

theorem lower_scalar (hw : ∀ x, 0 < eval x w) (hf : f ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ (p : Cell n → Tensor ℝ) (d : ℝ) (c : ℂ),
      C * cost n d ≤ ‖Finite.embed (column w f p d - c • (1 : Repeat.State))‖ := by
  refine ⟨_, half_pos (amplitude_pos hw hf), ?_⟩
  filter_upwards [eventually_ge_atTop 20, lower_raw hw hf] with n hn he p d c
  rw [map_sub]
  exact he _ d _ (atMetric_conformal w p) (silent_scalar hn c)

#print axioms amplitude
#print axioms amplitude_pos
#print axioms coefficient_limit
#print axioms response_floor
#print axioms lower_raw
#print axioms lower_for
#print axioms lower_scalar

end ADM.Split.FlatPair.Conformal
