import GraphKinematicsTrace
import GraphKinematicsPower

/-! # Passing from bounded high-frequency responses to their sample limits -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

namespace Mode

theorem small {u : ℕ → Lp ℂ 2 μ} {B : Ω → ℝ}
    (hb : MemLp B 2 μ) (hw : ∀ n, ∀ᵐ z ∂μ, ‖u n z‖ ≤ B z)
    (ht : ∀ᵐ z ∂μ, Tendsto (fun n => u n z) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  have hb' : MemLp B (↑(2:ℕ)) μ := by simpa using hb
  have h : Tendsto (fun n => ⟪u n,u n⟫_ℂ) atTop (𝓝 0) := by
    simp_rw [L2.inner_def]
    have hv := tendsto_integral_of_dominated_convergence
      (F:=fun n z => ⟪u n z,u n z⟫_ℂ) (f:=fun _ => 0)
      (fun z => ‖B z‖^2)
      (fun n => (L2.integrable_inner (𝕜:=ℂ) (u n) (u n)).aestronglyMeasurable)
      (hb'.integrable_norm_pow (by decide))
    suffices h₁ : ∀ n, ∀ᵐ z ∂μ, ‖⟪u n z,u n z⟫_ℂ‖ ≤ ‖B z‖^2 by
      have h₂ : ∀ᵐ z ∂μ, Tendsto (fun n => ⟪u n z,u n z⟫_ℂ) atTop (𝓝 0) := by
        filter_upwards [ht] with z hz
        simpa only [inner_zero_left] using hz.inner (𝕜:=ℂ) hz
      simpa only [integral_zero] using hv h₁ h₂
    intro n
    filter_upwards [hw n] with z hz
    refine (norm_inner_le_norm _ _).trans ?_
    rw [←pow_two]
    exact pow_le_pow_left₀ (norm_nonneg _) (hz.trans (le_abs_self _)) 2
  have h₁ := ((Complex.continuous_re.tendsto 0).comp h).sqrt
  have hp (v : Lp ℂ 2 μ) : (⟪v,v⟫_ℂ).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) v
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def,hp,Real.sqrt_sq (norm_nonneg _),
    Complex.zero_re,Real.sqrt_zero,sub_zero] using h₁

theorem dominated {u : ℕ → Lp ℂ 2 μ} {F : Ω → ℂ} {B : Ω → ℝ}
    (hb : MemLp B 2 μ) (hw : ∀ n, ∀ᵐ z ∂μ, ‖u n z‖ ≤ B z)
    (ht : ∀ᵐ z ∂μ, Tendsto (fun n => u n z) atTop (𝓝 (F z))) :
    ∃ x : Lp ℂ 2 μ, ⇑x =ᵐ[μ] F ∧ Tendsto u atTop (𝓝 x) := by
  have hF : ∀ᵐ z ∂μ, ‖F z‖ ≤ B z := by
    filter_upwards [ht,ae_all_iff.mpr hw] with z hz h
    exact le_of_tendsto hz.norm (Eventually.of_forall h)
  have hi : MemLp F 2 μ := hb.mono'
    (aestronglyMeasurable_of_tendsto_ae _ (fun n => Lp.aestronglyMeasurable (u n)) ht) hF
  let x := hi.toLp F
  have he : ⇑x =ᵐ[μ] F := hi.coeFn_toLp
  refine ⟨x,he,?_⟩
  suffices Tendsto (fun n => u n-x) atTop (𝓝 0) by simpa using this.add_const x
  apply small (hb.add hb)
  · intro n
    filter_upwards [hw n,hF,he,Lp.coeFn_sub (u n) x] with z hz h h₁ h₂
    rw [h₂,Pi.sub_apply,h₁]
    exact (norm_sub_le _ _).trans (add_le_add hz h)
  filter_upwards [ht,he,ae_all_iff.mpr fun n => Lp.coeFn_sub (u n) x] with z hz h hs
  simp only [hs,Pi.sub_apply,h]
  simpa using hz.sub_const (F z)

end Mode
#print axioms Mode.small
#print axioms Mode.dominated
end ADM.GraphKinematics
