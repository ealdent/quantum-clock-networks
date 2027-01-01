import TorusSignalLimit
import TorusSignalFlip

/-! # Integrating the mixed response over all spectator modes -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Panel
open LatticeCharge (Site)
variable {g : Fin 5} {j : Site} {F : ℝ → Labels → ℝ} {H : E → ℝ} {K : Set E}
  {d X P Q₀ Q₁ P₀ P₁ : E} (p : Panel g j F H K d X P Q₀ Q₁ P₀ P₁)
include p

theorem integral_limit (hK : (∫ z, kernel j z ∂law AllMode) = 0) :
    Tendsto (fun u => witness g j (F u) / u^3) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z, weight g j z * (third H d (wave j Q₀ Q₁ P₀ P₁ z)
        (wave j Q₀ Q₁ P₀ P₁ z) (hom g X P z) / 2) ∂law AllMode)) := by
  obtain ⟨B,_,hb⟩ := p.bound
  let M (z : Labels) := |weight g j z| * (B * ‖shear g z‖ * (‖plus j z‖ + ‖minus j z‖)^2)
  have hi : Integrable M (law AllMode) :=
    ((weight_good g j).abs.mul (((Good.const B).mul (Good.slot _)).mul
      (((Good.slot _).add (Good.slot _)).pow 2))).int
  let G (u : ℝ) (z : Labels) := weight g j z * stencil g j F u z
  have hm : ∀ᶠ u in 𝓝[>] (0:ℝ), AEStronglyMeasurable (G u) (law AllMode) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hc (s t : ℝ) := (p.measurable u hu).comp (clipped_meas g j s t)
    unfold G stencil stagger
    exact ((weight_good g j).meas.mul
      ((((hc 1 1).add (hc 1 (-1))).sub (measurable_const.mul (hc 1 0))).sub
        (((hc (-1) 1).add (hc (-1) (-1))).sub (measurable_const.mul (hc (-1) 0))) |>.div_const _)
      ).aestronglyMeasurable

  refine Tendsto.congr' (f₁:=fun u => ∫ z, G u z ∂law AllMode) ?_
    (tendsto_integral_filter_of_dominated_convergence M hm ?_ hi ?_)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    obtain ⟨_,hu'⟩ := p.bounded u hu
    exact stencil_integral _ _ (p.measurable u hu) hu' hK
  · filter_upwards [self_mem_nhdsWithin] with u hu
    filter_upwards with z
    unfold G
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _ hu z) (abs_nonneg _)
  filter_upwards with z
  exact (p.limit z).const_mul _

#print axioms integral_limit
end Panel
end ADM.Quantum.AntiWick.Infinite.Signal
