import SliceLocalSlopeAutoSmooth
import SliceDirectPlotBoundBaire

/-! # Operator-norm regularity as a consequence on complete fibers -/
noncomputable section
namespace ADM.Slice.Local.Slope
open Pair Filter
open LocalWeight (Dom Fixed oneGen pulseGen one_congr)
open Sample.Binary (weights site probe inclined inclined_jet inclined_good inclined_origin
  response pulse_slope coord)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : Bool → Frame} {i₀ : Bool} {R A : Surface} {h : ℝ} {Q B : Jet → Op E}
  {k : Fin 3} {K L : Module.End ℂ (Dom F i₀ E)}
  {m : V →L[ℝ] ℝ} {v : E} {Φ Ψ : Dom F i₀ E}
open scoped NNReal
variable {z : Jet}

/-- Constants recover the zeroth order term everywhere on the common patch,
including jets where the geometry cannot distinguish the two branches. -/
theorem Acts.smooth_correction (ha : Acts F i₀ h Q B k K L) (hz : z ∈ Multi.common F)
    (v : E) : ContDiffAt ℝ ∞ (fun w => B w v) z := by
  let Φ := Auto.bit F i₀ v
  have ht : Test (Multi.chart F i₀) site (K Φ).val := (K Φ).property
  have hp := Auto.bend_plot 0 0 z
  have hg := Auto.bend_good (f:=Multi.chart F i₀) hz 0 0
  refine (ht.smooth hp hg).congr_of_eventuallyEq ?_
  filter_upwards [hp.eventually_good hg] with w hw
  have he (i : Bool) :
      (Auto.field F i₀ E i h Φ).val (Auto.bend 0 0 w) = 0 := by
    change (-Complex.I * (h:ℂ)) •
      delta (Multi.chart F i₀) site (deform (F i) 1 0) (fun _ => v) (Auto.bend 0 0 w) = 0
    rw [delta_at hw,vary,deriv_const',smul_zero]
  rw [ha.unit Φ _ hw,Auto.bend_origin]
  have he' : (oneGen F i₀ (weights (Q w)) h Φ).val (Auto.bend 0 0 w) = 0 := by
    simp only [oneGen,Multi.gen_apply,Submodule.coe_sum,Finset.sum_apply,Sample.post_apply,
      he,map_zero,Finset.sum_const_zero]
  rw [he',zero_add]
  rfl

variable [CompleteSpace E]

private theorem local_bound {P : Jet → Op E}
    (hp : ∀ v : E, ContDiffAt ℝ ∞ (fun w => P w v) z) :
    ∃ C : ℝ≥0, ∃ V ∈ 𝓝 z, LipschitzOnWith C P V := by
  apply Direct.uniform_plot_bound
  intro v
  have hc : ContDiffAt ℝ 1 (fun w => P w v) z := (hp v).of_le (by simp)
  obtain ⟨C,V,hV,hl⟩ := hc.exists_lipschitzOnWith
  refine ⟨C,C.coe_nonneg,V,hV,?_⟩
  intro x hx y hy
  rw [← dist_eq_norm]
  exact hl.dist_le_mul x hx y hy

theorem Acts.correction_lipschitz (ha : Acts F i₀ h Q B k K L)
    (hz : z ∈ Multi.common F) : ∃ C : ℝ≥0, ∃ V ∈ 𝓝 z, LipschitzOnWith C B V :=
  local_bound (ha.smooth_correction hz)

theorem Acts.weight_lipschitz (ha : Acts F i₀ h Q B k K L)
    (hz : z ∈ Multi.common F)
    (hd : (F false).g z.1 ≠ (F true).g z.1 ∨ (F false).n z ≠ (F true).n z)
    (hh : h ≠ 0) :
    ∃ C : ℝ≥0, ∃ V ∈ 𝓝 z, LipschitzOnWith C Q V :=
  local_bound (ha.smooth_weight hz hd hh)

#print axioms Acts.smooth_correction
#print axioms Acts.correction_lipschitz
#print axioms Acts.weight_lipschitz
end ADM.Slice.Local.Slope
