import ModularTime.TwoSources

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

open scoped Matrix.Norms.Operator

theorem response_slope : HasDerivAt response ((-Complex.I) • op) 0 := by
  have a := first_row 0
  have b := last_row 0
  rw [initial.1,initial.2] at a b
  apply by_row
  intro i j
  fin_cases i <;> fin_cases j
  · convert a using 1
    norm_num [op]
  · convert b.div_const 3 using 1
    norm_num [op]
    all_goals ring
  · convert b using 1
    norm_num [op]
  · convert a.sub ((b.const_mul 8).div_const 3) using 1
    norm_num [op]
    all_goals ring

/-- Equal steps back along a chain from t to zero, in the two
frame coordinates. Convergence in operator norm applies to every
input in the two-dimensional reading. -/
theorem product_limit (t : ℝ) :
    Tendsto (fun n : ℕ => (change (overlap 0 (t/n)))^n) atTop (𝓝 (response t)) := by
  simp only [connection,sub_zero]
  exact product_rule start origin transfer_slope response_slope composes t

def observed (t : ℝ) (n : ℕ) :=
  ‖((change (overlap 0 (t/n)))^n) 1 0‖^2/3

/-- The joint probability of passing the intermediate projections
and observing the initially absent direction at the end. -/
theorem observed_limit (t : ℝ) :
    Tendsto (observed t) atTop (𝓝 (3/19 * Real.sin (Real.sqrt 19*t/3)^2)) := by
  rw [← prob]
  have h : Tendsto (fun n : ℕ => ((change (overlap 0 (t/n)))^n) 1 0)
      atTop (𝓝 (away t)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (product_limit t) 1) 0
  exact (h.norm.pow 2).div_const 3

end ModularTime.RayModel
end
