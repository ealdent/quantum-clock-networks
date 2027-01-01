import DustTowerMotion
import DustFading

/-!
# Late-time orthogonality for the Hilbert sum

If the one-band amplitudes decay, so do all transition amplitudes on
the entire completion. The summable bound on tower contributions is
independent of time. In particular this applies to Lebesgue measure.
-/

noncomputable section
namespace DustEnergy.Towers
open MeasureTheory Filter
open scoped InnerProductSpace Topology
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {W : Type} [AddCommGroup W] [Module ℂ W] {H : Module.End ℂ W}
variable (T : Towers H) (B : Band)

theorem decays (h : B.Decays) (g f : T.Space B) :
    Tendsto (fun t => ⟪g, T.evolve B t f⟫_ℂ) (cocompact ℝ) (𝓝 0) := by
  let b (i : T.Index) := ‖g i‖ * ‖f i‖
  have hb : Integrable b Measure.count :=
    (Lp.memLp g).norm.integrable_mul (Lp.memLp f).norm
  have point (t : ℝ) (i : T.Index) : T.evolve B t f i = B.evolve t (f i) :=
    T.component_evolve B t f i
  haveI : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  have d : Tendsto (fun t => ∫ i, ⟪g i, T.evolve B t f i⟫_ℂ ∂Measure.count)
      (cocompact ℝ) (𝓝 (∫ _ : T.Index, (0 : ℂ) ∂Measure.count)) := by
    refine tendsto_integral_filter_of_dominated_convergence b
      (Eventually.of_forall fun t =>
        (L2.integrable_inner (𝕜 := ℂ) g (T.evolve B t f)).aestronglyMeasurable)
      (Eventually.of_forall fun t => Eventually.of_forall fun i => ?_) hb
      (Eventually.of_forall fun i => ?_)
    · refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
      rw [point, B.evolve_norm]
    · exact (h (g i) (f i)).congr fun t => by rw [point]
  rw [integral_zero] at d
  exact d.congr fun t => (L2.inner_def g (T.evolve B t f)).symm

theorem no_projective_returns (h : B.Decays) (f : T.Space B) (hf : f ≠ 0)
    (t : ℕ → ℝ) (ht : Tendsto (fun n => |t n|) atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ = 1) :
    ¬ Tendsto (fun n => z n • T.evolve B (t n) f) atTop (𝓝 f) := by
  have ht' : Tendsto t atTop (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop, ← comap_abs_atTop, tendsto_comap_iff]
    exact ht
  intro hret
  have hlim : Tendsto (fun n => ‖⟪f, z n • T.evolve B (t n) f⟫_ℂ‖)
      atTop (𝓝 ‖⟪f,f⟫_ℂ‖) := (tendsto_const_nhds.inner hret).norm
  simp only [inner_smul_right, norm_mul, hz, one_mul] at hlim
  have en := tendsto_nhds_unique hlim (((T.decays B h f f).comp ht').norm)
  rw [norm_zero, norm_eq_zero, inner_self_eq_zero] at en
  exact hf en

#print axioms decays
#print axioms no_projective_returns
end DustEnergy.Towers
