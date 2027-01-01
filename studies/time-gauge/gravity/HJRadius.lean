import HJLinearResponse

/-! # The gradient series has no common second-variation radius

For a fixed low mode we prove a sufficient convergence condition.
For a single sufficiently high mode even decay of the terms fails.
A separating test reduces both assertions to actual real numbers.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler Gradient Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 800000

variable (c : ℝ)

theorem correction_zero (n : ℕ) : (correction c n).val background = 0 := by
  have he := congrFun (congrArg Subtype.val (system.phase_weight c n)) background
  change (scaleAt (correction c n)).val background =
    wt n * (correction c n).val background at he
  rw [scaleAt, directionAt_eval, stationary, map_zero, LinearMap.zero_apply] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (wt_ne n)

namespace Mode
variable {k : ℕ} (m : Mode k)

theorem test_exists : ∃ w, region.calculus.pair m.p w = 1 := by
  obtain ⟨w,hw⟩ : ∃ w, region.calculus.pair m.p w ≠ 0 := by
    by_contra! h
    exact m.covector_ne (region.calculus.separates _ h)
  refine ⟨(region.calculus.pair m.p w)⁻¹ • w, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]

def test := m.test_exists.choose

theorem normalized : region.calculus.pair m.p m.test = 1 :=
  m.test_exists.choose_spec

theorem measured (hc : c ≠ 0) (n : ℕ) :
    region.calculus.pair (hessianAt background (correction c n) m.v) m.test =
      modeCoeff c k n := by
  rw [m.eigenvalue c hc, map_smul, LinearMap.smul_apply, m.normalized, smul_eq_mul, mul_one]

theorem low (hc : c ≠ 0) (r : ℝ) (h : |r| * ratio c k < 1) :
    Summable (fun n : ℕ =>
      r^(n+1) * region.calculus.pair (hessianAt background (correction c n) m.v) m.test) := by
  have h₀ : 0 ≤ |r| * ratio c k := by unfold ratio; positivity
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one h₀ h).mul_left |r * (4*(k:ℝ)^2/c)|) fun n => ?_
  rw [Real.norm_eq_abs, m.measured c hc, term_abs]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (pow_nonneg h₀ n)) (mag_bounds n).2

theorem high_mode (hc : c ≠ 0) (hk : 0 < k) (r : ℝ) (hr : r ≠ 0)
    (h : 2 ≤ |r| * ratio c k) :
    ¬ Tendsto (fun n : ℕ =>
      r^(n+1) * region.calculus.pair (hessianAt background (correction c n) m.v) m.test)
      atTop (𝓝 0) := by
  simp only [m.measured c hc]
  exact above c k hc hk r hr h

end Mode

theorem no_common_radius (hc : c ≠ 0) (r : ℝ) (hr : r ≠ 0) :
    ∃ (v w : Fields J), ¬ Summable (fun n : ℕ =>
      r^(n+1) * region.calculus.pair (hessianAt background (correction c n) v) w) := by
  obtain ⟨k,hk,h⟩ := high c hc r hr
  let m := scalarMode k hk
  exact ⟨m.v, m.test, fun hs => m.high_mode c hc hk r hr h hs.tendsto_atTop_zero⟩

#print axioms correction_zero
#print axioms Mode.normalized
#print axioms Mode.measured
#print axioms Mode.low
#print axioms Mode.high_mode
#print axioms no_common_radius
end ADM.Quantum.HJ
