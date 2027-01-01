import TorusSharpPeak
import TorusOrbitFlowShearProbe

/-! # The actual saturated shear has an attained peak above its plateau -/
noncomputable section
namespace ADM.Quantum.Sharp
open Filter Set TorusAtlas.Clip
open scoped Topology NNReal
set_option maxHeartbeats 620000

variable {a k y : ℝ}

def clipped (a k x : ℝ) : ℝ := single a (k*x)

theorem clipped_le (ha : 0 < a) (k x : ℝ) : |clipped a k x| ≤ a :=
  single_le ha _

theorem clipped_continuous (a k : ℝ) : Continuous (clipped a k) :=
  (single_cont a).comp (continuous_const.mul continuous_id)

theorem clipped_lipschitz (ha : 0 < a) (hk : 0 < k) :
    ∃ K : ℝ≥0, LipschitzWith K (clipped a k) := by
  obtain ⟨M,hM⟩ := Osgood.shear_clip_cap ha
  have hj : Osgood.JetCap univ (clipped a k) (M*1+M*1*1) k :=
    hM.comp (Osgood.JetCap.dilate ℝ hk.le)
  refine ⟨⟨_,mul_nonneg hj.nonneg hj.scale⟩,lipschitzWith_of_nnnorm_fderiv_le
    (fun x => hj.diff (mem_univ x)) fun x => ?_⟩
  exact hj.first x (mem_univ x)

private theorem single_nn (a : ℝ) (hy : 0 ≤ y) : 0 ≤ single a y :=
  mul_nonneg (factor_pos _).le hy

/-- The output never drops below half the radius after this threshold. -/
theorem single_floor (ha : 0 < a) (hy : a/2 ≤ y) : a/2 ≤ single a y := by
  have he := pow_le_pow_left₀ (half_pos ha).le hy 2
  rw [div_pow] at he
  refine le_of_sq_le_sq ?_ (single_nn a ((half_pos ha).le.trans hy))
  rw [single,radial,mul_pow,div_pow]
  norm_num at he ⊢
  exact radial_ge ha he

/-- The entire open transition region is strictly above the plateau. -/
theorem single_above (ha : 0 < a) (hy : a/2 < y) (hs : y^2 < a^2/2) :
    a/2 < single a y := by
  let z := y^2 / a^2
  have hl : 1/4 < z := (lt_div_iff₀ (pow_pos ha 2)).mpr (by
    linarith only [pow_lt_pow_left₀ hy (half_pos ha).le (by decide : (2:ℕ) ≠ 0)])
  have hh : z < 1/2 := (div_lt_iff₀ (pow_pos ha 2)).mpr (by linarith)
  have hd : denominator z < 4*z := by
    have h := Real.smoothTransition.lt_one_of_lt_one (by linarith : 4*z-1 < 1)
    unfold denominator
    linarith only [mul_lt_mul_of_pos_left h (by linarith : 0 < 4*z-1)]
  have hsq : (a/2)^2 < (single a y)^2 := by
    rw [single,radial,mul_pow,factor_sq,one_div,lt_inv_mul_iff₀ (denom_pos _)]
    refine (mul_lt_mul_of_pos_right hd (by positivity : 0 < (a/2)^2)).trans_eq ?_
    unfold z
    field_simp
    ring
  exact lt_of_not_ge fun he => hsq.not_ge
    (pow_le_pow_left₀ (single_nn a ((half_pos ha).trans hy).le) he 2)

/-- Beyond the transition, the positive tail is exactly constant. -/
theorem single_plateau (ha : 0 < a) (hy : 0 ≤ y) (hs : a^2/2 ≤ y^2) :
    single a y = a/2 := by
  have hu : 1/2 ≤ y^2/a^2 := (le_div_iff₀ (pow_pos ha 2)).mpr (by linarith)
  have hp : 0 < y^2 := (half_pos (pow_pos ha 2)).trans_le hs
  have he : (single a y)^2 = (a/2)^2 := by
    rw [single,radial,mul_pow,factor_sq,TorusAtlas.Clip.outer hu]
    have hne : y ≠ 0 := by intro h; rw [h] at hp; norm_num at hp
    field_simp [hne]
    ring
  exact le_antisymm (le_of_sq_le_sq he.le (half_pos ha).le)
    (le_of_sq_le_sq he.ge (single_nn a hy))

theorem clipped_odd (a k x : ℝ) : clipped a k (-x) = -clipped a k x := by
  simp only [clipped,mul_neg,single,radial,neg_sq]

theorem clipped_plateau (ha : 0 < a) (hk : 0 < k) {x : ℝ} (hx : a/k ≤ x) :
    clipped a k x = a/2 := by
  have he : a ≤ k*x := (div_le_iff₀' hk).mp hx
  exact single_plateau ha (ha.le.trans he)
    ((half_le_self (sq_nonneg a)).trans (pow_le_pow_left₀ ha.le he 2))

theorem clipped_atTop (ha : 0 < a) (hk : 0 < k) :
    Tendsto (clipped a k) atTop (𝓝 (a/2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (a/k)] with x hx
  exact (clipped_plateau ha hk hx).symm

theorem clipped_atBot (ha : 0 < a) (hk : 0 < k) :
    Tendsto (clipped a k) atBot (𝓝 (-(a/2))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (-(a/k))] with x hx
  rw [← clipped_plateau ha hk (show a/k ≤ -x by linarith),clipped_odd,neg_neg]

/-- A strict bump at kx = 3a/5 and a lower floor from kx = a/2 suffice
to force a finite global maximum of the quantum configuration multiplier. -/
theorem clipped_peak (ha : 0 < a) (hk : 0 < k) :
    ∃ t₀ : ℝ, (∀ t, smear (clipped a k) t ≤ smear (clipped a k) t₀) ∧
      a/2 < smear (clipped a k) t₀ := by
  apply peak (clipped_continuous a k) (clipped_le ha k) (clipped_atTop ha hk)
    (clipped_atBot ha hk) (half_pos ha) (R:=a/2/k) (m:=3*a/5/k)
  · intro x hx
    exact single_floor ha ((div_le_iff₀' hk).mp hx)
  · exact div_lt_div_of_pos_right (by linarith) hk
  · rw [clipped,mul_div_cancel₀ _ hk.ne']
    exact single_above ha (by linarith) (by nlinarith only [sq_pos_of_pos ha])

#print axioms clipped_le
#print axioms clipped_continuous
#print axioms clipped_lipschitz
#print axioms single_floor
#print axioms single_above
#print axioms single_plateau
#print axioms clipped_atTop
#print axioms clipped_atBot
#print axioms clipped_peak
end ADM.Quantum.Sharp
