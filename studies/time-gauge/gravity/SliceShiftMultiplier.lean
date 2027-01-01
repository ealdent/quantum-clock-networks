import SliceShiftBase
import TorusSharpDiagonal
import Mathlib.Topology.ContinuousMap.Bounded.Star

/-! # Faithful multiplication representation on the line -/
noncomputable section
namespace ADM.Slice.Shift
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace BoundedContinuousFunction ComplexConjugate
set_option maxHeartbeats 900000

private def action (f : ℝ →ᵇ ℂ) : H →L[ℂ] H :=
  ADM.Quantum.Sharp.multiply f f.continuous.measurable
    (Eventually.of_forall fun r => f.norm_coe_le_norm r)

private theorem action_ae (f : ℝ →ᵇ ℂ) (ψ : H) :
    ⇑(action f ψ) =ᵐ[volume] fun r => f r * ψ r :=
  ADM.Quantum.Sharp.multiply_ae _ _ _ _

def multiplier : (ℝ →ᵇ ℂ) →ₐ[ℂ] (H →L[ℂ] H) where
  toFun := action
  map_one' := by
    refine ContinuousLinearMap.ext fun ψ => Lp.ext ?_
    filter_upwards [action_ae 1 ψ] with x h
    simpa using h
  map_zero' := by
    refine ContinuousLinearMap.ext fun ψ => Lp.ext ?_
    filter_upwards [action_ae 0 ψ, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x h hz
    change action 0 ψ x = (0 : H) x
    rw [h, hz]
    exact zero_mul _
  map_add' f g := by
    refine ContinuousLinearMap.ext fun ψ => Lp.ext ?_
    filter_upwards [action_ae (f+g) ψ, Lp.coeFn_add (action f ψ) (action g ψ),
      action_ae f ψ, action_ae g ψ] with x h ha hf hg
    rw [ContinuousLinearMap.add_apply, h, ha, Pi.add_apply, hf, hg]
    exact add_mul _ _ _
  map_mul' f g := by
    refine ContinuousLinearMap.ext fun ψ => Lp.ext ?_
    filter_upwards [action_ae (f*g) ψ, action_ae f (action g ψ), action_ae g ψ] with x h hf hg
    rw [ContinuousLinearMap.mul_apply, h, hf, hg]
    exact mul_assoc _ _ _
  commutes' z := by
    refine ContinuousLinearMap.ext fun ψ => Lp.ext ?_
    filter_upwards [action_ae (algebraMap ℂ (ℝ →ᵇ ℂ) z) ψ, Lp.coeFn_smul z ψ] with x h i
    rw [h, BoundedContinuousFunction.algebraMap_apply, smul_eq_mul, mul_one]
    exact i.symm

theorem multiplier_ae (f : ℝ →ᵇ ℂ) (ψ : H) :
    ⇑(multiplier f ψ) =ᵐ[volume] fun r => f r * ψ r := action_ae f ψ

theorem multiplier_adjoint (f : ℝ →ᵇ ℂ) :
    ContinuousLinearMap.adjoint (multiplier f) = multiplier (star f) := by
  refine ContinuousLinearMap.ext fun ψ => ext_inner_left ℂ fun φ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplier_ae f φ, multiplier_ae (star f) ψ] with x h k
  rw [h, k, BoundedContinuousFunction.star_apply, Complex.star_def]
  simp only [RCLike.inner_apply, map_mul]
  ring

theorem multiplier_commute (f g : ℝ →ᵇ ℂ) : Commute (multiplier f) (multiplier g) := by
  change multiplier f * multiplier g = multiplier g * multiplier f
  rw [← map_mul, ← map_mul, mul_comm]

theorem multiplier_supported (f : ℝ →ᵇ ℂ) {ψ : H} {K : Set ℝ} (hs : Supported K ψ) :
    Supported K (multiplier f ψ) := by
  filter_upwards [hs, multiplier_ae f ψ] with x hp hm h
  rw [hm, hp h, mul_zero]

/-- A localized approximate eigenvector estimate, with no dependence on the
symbol outside the support. -/
theorem multiplier_error_on (f : ℝ →ᵇ ℂ) {ψ : H} {K : Set ℝ} (hs : Supported K ψ)
    {c : ℂ} {ε : ℝ} (he : ∀ r ∈ K, ‖f r - c‖ ≤ ε) :
    ‖multiplier f ψ - c • ψ‖ ≤ ε * ‖ψ‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (multiplier f ψ) (c • ψ), multiplier_ae f ψ,
    Lp.coeFn_smul c ψ, hs] with r hr hm hc hp
  rw [hr, Pi.sub_apply, hm, hc, Pi.smul_apply, smul_eq_mul, ← sub_mul, norm_mul]
  by_cases hk : r ∈ K
  · exact mul_le_mul_of_nonneg_right (he r hk) (norm_nonneg _)
  · rw [hp hk, norm_zero, mul_zero, mul_zero]

theorem exists_localized_near {x : ℝ} {P : ℝ → Prop} (hp : ∀ᶠ r in 𝓝 x, P r) :
    ∃ ψ : H, ‖ψ‖ = 1 ∧ Supported {r | P r} ψ := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp hp
  obtain ⟨ψ,hψ,hs⟩ := exists_localized (show x-δ/2 < x+δ/2 by linarith)
  refine ⟨ψ,hψ,?_⟩
  filter_upwards [hs] with r hr hn
  apply hr
  rintro ⟨ha,hb⟩
  apply hn
  apply h
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem multiplier_norm (f : ℝ →ᵇ ℂ) : ‖multiplier f‖ = ‖f‖ := by
  apply le_antisymm
  · apply (multiplier f).opNorm_le_bound (norm_nonneg _)
    intro ψ
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [multiplier_ae f ψ] with r h
    rw [h, norm_mul]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm r) (norm_nonneg _)
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro x
    by_contra! hn
    obtain ⟨c,hc,hx⟩ := exists_between hn
    have hc0 : 0 < c := lt_of_le_of_lt (norm_nonneg _) hc
    obtain ⟨ψ,hψ,hs⟩ := exists_localized_near
      (show ∀ᶠ r in 𝓝 x, c < ‖f r‖ from f.continuous.norm.continuousAt.eventually
        (lt_mem_nhds hx))
    have hlow : ‖(c : ℂ) • ψ‖ ≤ ‖multiplier f ψ‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hs, Lp.coeFn_smul (c : ℂ) ψ, multiplier_ae f ψ] with r hr ha hb
      rw [ha, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hc0, hb, norm_mul]
      by_cases hk : c < ‖f r‖
      · exact mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)
      · rw [hr hk, norm_zero, mul_zero, mul_zero]
    have h := hlow.trans ((multiplier f).le_opNorm ψ)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0, hψ, mul_one,
      mul_one] at h
    exact hc.not_ge h

theorem multiplier_isometry : Isometry multiplier :=
  AddMonoidHomClass.isometry_of_norm multiplier multiplier_norm

theorem multiplier_injective : Function.Injective multiplier := multiplier_isometry.injective

#print axioms multiplier_adjoint
#print axioms multiplier_isometry
#print axioms multiplier_error_on

end ADM.Slice.Shift
