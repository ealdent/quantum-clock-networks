import TorusFluctReadUniform

/-! # Denominators and derivatives uniformly controlled without shrinking the window -/
noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter Set
open scoped Topology Uniformity ComplexConjugate
set_option maxHeartbeats 500000
variable {a T h t s ε δ : ℝ} {R : Family}

def floorP (a T : ℝ) := 1 / Real.sqrt (1 + (|a| * (1 + Real.exp (3*T)))^2) / 2

theorem floorP_pos (a T : ℝ) : 0 < floorP a T := by unfold floorP; positivity

theorem floorP_limit (a : ℝ) (ht : |t| ≤ T) :
    2 * floorP a T ≤ (entries (solution a) t).1 := by
  have ht₁ := (abs_le.mp ht).1
  have hx : |1 - Real.exp (-(3*t))| ≤ 1 + Real.exp (3*T) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one,abs_of_pos (Real.exp_pos _)]
    exact add_le_add le_rfl (Real.exp_le_exp.mpr (by linarith))
  have hd : |elapsed a t| ≤ |a| * (1 + Real.exp (3*T)) := by
    rw [elapsed,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
    exact (div_le_self (by positivity) (by norm_num)).trans (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  have hh := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hh
  change 2 * floorP a T ≤ (solution a 0 0 t).re
  rw [solution_re00,floorP,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← one_div]
  exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (add_le_add le_rfl hh))

theorem Approx.denominator (H : Approx a T R) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → floorP a T ≤ (readPair R h t).1 := by
  filter_upwards [H.pair_uniform _ (floorP_pos a T)] with h hh t ht
  specialize hh t ht
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq] at hh
  linarith only [(abs_lt.mp hh.1).2,floorP_limit a ht]

theorem Approx.signal_deriv_uniform (H : Approx a T R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → ∃ z : ℝ,
      HasDerivAt (signal R h) z t ∧ |z - lambda a t| < ε := by
  have hp := H.jet_comp slope
    (fun t => slope_continuous (p:=readJet (solution a) t) (solution_re_pos a t)) hε
  filter_upwards [H.denominator,H.uniform_deriv 0 0 ε hε,H.uniform_deriv 0 1 ε hε,hp]
    with h hd h₁ h₂ hu t ht
  obtain ⟨_,hP,_⟩ := h₁ t ht
  obtain ⟨_,hQ,_⟩ := h₂ t ht
  refine ⟨slope (readJet (R h) t),
    read_deriv ((floorP_pos a T).trans_le (hd t ht)) hP.differentiableAt hQ.differentiableAt,?_⟩
  rw [← slope_solution]
  exact hu t ht

def minRate (a T : ℝ) := |a| * Real.exp (-(3*T)) / 2

theorem minRate_pos (ha : a ≠ 0) (T : ℝ) : 0 < minRate a T := by
  have := abs_pos.mpr ha
  unfold minRate
  positivity

theorem Approx.derivative_floor (H : Approx a T R) (ha : a ≠ 0) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → ∃ z : ℝ,
      HasDerivAt (signal R h) z t ∧ minRate a T ≤ |z| := by
  filter_upwards [H.signal_deriv_uniform _ (minRate_pos ha T)] with h hh t ht
  obtain ⟨z,hz,hz'⟩ := hh t ht
  refine ⟨z,hz,?_⟩
  have hh' : 2*minRate a T ≤ |lambda a t| := by
    rw [minRate,lambda,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [(abs_le.mp ht).2])) (abs_nonneg _)
  rw [abs_sub_comm] at hz'
  linarith only [hz',hh',abs_sub_abs_le_abs_sub (lambda a t) z]

#print axioms floorP_limit
#print axioms Approx.denominator
#print axioms Approx.signal_deriv_uniform
#print axioms Approx.derivative_floor

end ADM.Quantum.Osgood.Fluct
