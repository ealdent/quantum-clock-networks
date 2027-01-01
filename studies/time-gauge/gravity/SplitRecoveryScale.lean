import SplitRecoveryGraph

/-! # The original units and exclusion of finite graph limits -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 700000
variable {β κ : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {x y : ℕ → H} {v : H}

open scoped ComplexConjugate

def rescale (s : ℕ → ℝ) (A : ℕ → Op β κ) (j : ℕ) : Op β κ := (s j : ℂ)⁻¹ • A j
def normalize (s : ℕ → ℝ) (y : ℕ → H) (j : ℕ) := (s j : ℂ)⁻¹ • y j

theorem Realizes.scale_test (hJ : Realizes J) (c : ℂ) (u : Poly β κ) (v : H) :
    ⟪J (c • u),v⟫_ℂ = conj c * ⟪J u,v⟫_ℂ := by
  refine hJ.dense.induction_on
    (p:=fun t => ⟪J (c • u),t⟫_ℂ = conj c * ⟪J u,t⟫_ℂ) v
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.mul (continuous_const.inner continuous_id))) ?_
  intro w
  rw [hJ.inner,hJ.inner,gram_smul_left]

theorem Graph.rescaled (hg : Graph J A x y) (hJ : Realizes J) (s : ℕ → ℝ) :
    Graph J (rescale s A) x (normalize s y) := by
  intro j u
  rw [rescale,normalize,inner_smul_right,LinearMap.smul_apply,hJ.scale_test,map_inv₀,
    Complex.conj_ofReal,hg j]

private theorem scaled_norm {t : ℝ} (ht : 0 < t) (a : H) :
    ‖(t:ℂ)⁻¹ • a‖ = ‖a‖ / t := by
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_eq_mul_inv,mul_comm]

variable {s : ℕ → ℝ}
theorem Graph.ratio (hg : Graph J A x y) (h : Moments (rescale s A) V) (hJ : Realizes J)
    (hs : Tendsto s atTop atTop) (hx : Tendsto x atTop (𝓝 v))
    {r : ℝ} (hr : r < Real.sqrt V * ‖v‖) :
    ∀ᶠ j in atTop, r < ‖y j‖ / s j := by
  filter_upwards [(hg.rescaled hJ s).lower h hJ hx hr,
    hs.eventually (eventually_gt_atTop 0)] with j hj ht
  rw [←scaled_norm ht]
  exact hj

theorem Graph.shifted_ratio (hg : Graph J A x y) (h : Moments (rescale s A) V)
    (hJ : Realizes J) (h₁ : Centered (rescale s A))
    (hs : Tendsto s atTop atTop) (hx : Tendsto x atTop (𝓝 v))
    {b : ℕ → H} {w : H} (hb : Tendsto (normalize s b) atTop (𝓝 w))
    {r : ℝ} (hr : r < Real.sqrt V * ‖v‖) :
    ∀ᶠ j in atTop, ∀ z : ℂ, r < ‖y j - b j - z • x j‖ / s j := by
  filter_upwards [(hg.rescaled hJ s).uniform h hJ h₁ hx hb hr,
    hs.eventually (eventually_gt_atTop 0)] with j hj ht z
  rw [←scaled_norm ht,smul_sub,smul_sub,smul_smul]
  exact hj _

private theorem grows {a : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    {r : ℝ} (hr : 0 < r) (ha : ∀ᶠ j in atTop, r < a j / s j) :
    Tendsto a atTop atTop := by
  apply tendsto_atTop_mono' _ _ (hs.const_mul_atTop hr)
  filter_upwards [ha,hs.eventually (eventually_gt_atTop 0)] with j hj ht
  exact ((lt_div_iff₀ ht).mp hj).le

theorem Graph.escape (hg : Graph J A x y) (h : Moments (rescale s A) V) (hJ : Realizes J)
    (hs : Tendsto s atTop atTop) (hx : Tendsto x atTop (𝓝 v)) (hv : v ≠ 0) :
    Tendsto (fun j => ‖y j‖) atTop atTop := by
  have hp := mul_pos (Real.sqrt_pos.mpr h.positive) (norm_pos_iff.mpr hv)
  exact grows hs (half_pos hp) (hg.ratio h hJ hs hx (half_lt_self hp))

theorem Graph.shifted_escape (hg : Graph J A x y) (h : Moments (rescale s A) V)
    (hJ : Realizes J) (h₁ : Centered (rescale s A))
    (hs : Tendsto s atTop atTop) (hx : Tendsto x atTop (𝓝 v)) (hv : v ≠ 0)
    {b : ℕ → H} {w : H} (hb : Tendsto (normalize s b) atTop (𝓝 w)) (z : ℕ → ℂ) :
    Tendsto (fun j => ‖y j - b j - z j • x j‖) atTop atTop := by
  have hp := mul_pos (Real.sqrt_pos.mpr h.positive) (norm_pos_iff.mpr hv)
  apply grows hs (half_pos hp)
  filter_upwards [hg.shifted_ratio h hJ h₁ hs hx hb (half_lt_self hp)] with j hj
  exact hj (z j)

theorem Graph.shifted (hg : Graph J A x y) (h : Moments (rescale s A) V)
    (hJ : Realizes J) (h₁ : Centered (rescale s A))
    (hs : Tendsto s atTop atTop) (hx : Tendsto x atTop (𝓝 v)) (hv : v ≠ 0) (z : ℕ → ℂ) :
    Tendsto (fun j => ‖y j - z j • x j‖) atTop atTop := by
  have hz : Tendsto (normalize s (fun _ => (0:H))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards with j
    rw [normalize,smul_zero]
  simpa only [sub_zero] using hg.shifted_escape h hJ h₁ hs hx hv hz z

theorem Graph.no_limit (hg : Graph J A x y) (h : Moments (rescale s A) V)
    (hJ : Realizes J) (hs : Tendsto s atTop atTop) (hx : Tendsto x atTop (𝓝 v))
    (hv : v ≠ 0) (w : H) : ¬ Tendsto y atTop (𝓝 w) :=
  fun hy => not_tendsto_nhds_of_tendsto_atTop (hg.escape h hJ hs hx hv) _ hy.norm

#print axioms rescale
#print axioms normalize
#print axioms Realizes.scale_test
#print axioms Graph.rescaled
#print axioms Graph.ratio
#print axioms Graph.shifted_ratio
#print axioms Graph.escape
#print axioms Graph.shifted_escape
#print axioms Graph.shifted
#print axioms Graph.no_limit
end ADM.SplitWick.Recovery
