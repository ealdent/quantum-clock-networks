import Frontiers.path_capacity.extensions.DampedAdvantage

/-! The 80% test at motion π/4. Requiring both 80% retention and 80% conditional accuracy separates the mixed qubit example from every pure orbit with the prescribed dephased marginal. -/
namespace MixedDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {C : Clock 2}

open SignalRead DateBit ChosenDate
open Filter Topology

/-- Even the best finite-dimensional pure orbit falls short of four in five
when the source must successfully prepare at least four of every five attempts
in probability. The strict comparison needs no inverse-cosine evaluation. -/
theorem pure_eighty : ChosenDate.best (π/4) (4/5) < 4/5 := by
  have a : 0 < π/4 := by positivity
  have b : π/4 ≤ π/2 := by linarith
  have v := valid a.le b (by norm_num : (0:ℝ) < 4/5) (by norm_num)
  have t : 1/4 < cos (5*π/12) := by
    have w := gain_falls (by positivity : 0 < π/12) (show π/12 < π/6 by linarith)
      (by linarith)
    rw [gain,gain,sin_pi_div_six] at w
    field_simp at w
    rw [show 5*π/12 = π/2 - π/12 by ring,cos_pi_div_two_sub]
    linarith
  let y := step (π/4) (4/5)
  have h : 5*π/12 < y := by
    by_contra! m
    have u : cos (5*π/12) ≤ cos y :=
      cos_le_cos_of_nonneg_of_le_pi v.pos.le (by linarith [pi_pos]) m
    have r : (4/5)*(1+cos y) ≤ 1 := v.prepare
    linarith only [t,u,r]
  rw [best,min_eq_left b]
  change bound (π/4) y < 4/5
  rw [bound,gain]
  have g : π/4 * (sin y / y) < 3/5 := by
    rw [← mul_div_assoc,div_lt_iff₀ (show 0 < y from v.pos)]
    linarith only [h,mul_le_of_le_one_right a.le (sin_le_one y)]
  linarith only [g]

/-- A rational multiple of π gives an explicit physical witness. This does
not require solving for the optimal mixed-state frequency. -/
theorem mixed_eighty :
    ∃ z : ℝ, achieves (π/4) (4/5) z ∧ 4/5 < z := by
  let x := 19*π/50
  have a : 0 < x := by unfold x;positivity
  have h : x ≤ π/2 := by unfold x;linarith [pi_pos]
  have b : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],h⟩
  have t : cos x < 19/50 := by
    rw [show x = π/2-3*π/25 by unfold x;ring,cos_pi_div_two_sub]
    exact (sin_le (by positivity)).trans_lt (by linarith [pi_lt_d2])
  have k : 23/25 < sin x := by
    have p := sin_nonneg_of_nonneg_of_le_pi a.le (show x ≤ π by linarith)
    nlinarith [sin_sq_add_cos_sq x]
  have w : (4/5)*(1+(25/38)*cos x) ≤ 1 := by linarith only [t]
  have z : (25/38)*x ≤ π/4 := by unfold x;linarith
  exact ⟨_,design (by norm_num) (by norm_num) a h (by norm_num) w z,by linarith only [k]⟩

end
end MixedDate
