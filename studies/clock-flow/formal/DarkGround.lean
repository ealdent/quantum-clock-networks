import ClockFlow.EveryFiniteList

/-! A stationary mode missing at the source invalidates the
backward inference. Add w+d to the near space from cut one onwards.
If y is the previous far part of w, this deletes y+d from the far
space. It changes all the finite probabilities, not their limit. -/
noncomputable section
namespace ClockFlow.Persistent.Dark
open Filter Topology Prediction
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def kept (y d : Y) := (1+‖y‖^2)⁻¹ • (y-‖y‖^2 • d)

theorem split (y d : Y) :
    y-kept y d = (‖y‖^2/(1+‖y‖^2)) • (y+d) := by
  have p : 0 < 1+‖y‖^2 := by positivity
  apply smul_right_injective Y p.ne'
  dsimp only
  rw [kept,smul_sub,smul_inv_smul₀ p.ne',smul_smul,mul_div_cancel₀ _ p.ne']
  module

theorem orthogonal {y d : Y} (e : inner ℝ y d = 0) (h : ‖d‖ = 1) :
    inner ℝ (kept y d) (y+d) = 0 := by
  rw [kept,real_inner_smul_left,inner_sub_left,real_inner_smul_left,
    inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    e,real_inner_comm y d,e,h]
  ring

theorem projection {y d : Y} {K : Submodule ℝ Y} (a : y ∈ K) (b : d ∈ K)
    (e : inner ℝ y d = 0) (h : ‖d‖ = 1) :
    kept y d ∈ K ∧ inner ℝ (kept y d) (y+d) = 0 ∧
      ∀ v ∈ K, inner ℝ v (y+d) = 0 → inner ℝ v (y-kept y d) = 0 := by
  refine ⟨K.smul_mem _ (K.sub_mem a (K.smul_mem _ b)),orthogonal e h,?_⟩
  intro v _ z
  rw [split,real_inner_smul_right,z,mul_zero]

theorem size {y d : Y} (e : inner ℝ y d = 0) (h : ‖d‖ = 1) :
    ‖kept y d‖^2 = ‖y‖^2/(1+‖y‖^2) := by
  rw [kept,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,norm_sub_sq_real,
    real_inner_smul_right,e,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,h]
  field_simp
  ring

theorem reduced {p : ℝ} (h : 0 < p) : p/(1+p) < p := by
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

theorem same_limit {a q : ℝ} (p : 0 < a) (u : 0 < q) (h : q < 1) :
    Tendsto (fun n => (tail a q n/(1+tail a q n))/(q^n)^2)
      atTop (𝓝 (2*(1-a)/a)) := by
  have g := tail_limit p u h
  have f : Tendsto (fun n => tail a q n) atTop (𝓝 0) := by
    have w := g.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one u.le h).pow 2)
    simp at w
    apply w.congr'
    filter_upwards with n
    exact div_mul_cancel₀ _ (by positivity)
  have r := g.div (f.const_add 1) (by norm_num)
  simp only [add_zero,div_one] at r
  apply r.congr'
  filter_upwards with n
  rw [div_right_comm]
  rfl

end ClockFlow.Persistent.Dark
