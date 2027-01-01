import ConeObservation
import Mathlib.MeasureTheory.Function.L2Space

/-! # Actual L² position traces of selected Klein–Gordon solutions

The observation norm refers to the Lebesgue square integral of the position
field. The conserved charge agrees with this pairing on the initial slice.
-/
noncomputable section
namespace ADM.Cone.KG.Observe
open MeasureTheory Set Filter
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 850000
variable {κ v : ℝ} {U : ℝ × ℝ → ℝ}

/-- Complex position amplitudes with Lebesgue measure. -/
abbrev H := Lp ℂ 2 (volume : Measure ℝ)

theorem snapshot_mem (t : ℝ) (f : State v U κ) :
    MemLp (snapshot t f) 2 (volume : Measure ℝ) := by
  have hc : Continuous (snapshot t f) :=
    f.2.1.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    (square_integrable f.2.1 t)

def position (t : ℝ) : State v U κ →ₗ[ℂ] H where
  toFun f := (snapshot_mem t f).toLp _
  map_add' f g := MemLp.toLp_add (snapshot_mem t f) (snapshot_mem t g)
  map_smul' c f := MemLp.toLp_const_smul c (snapshot_mem t f)

theorem position_ae (t : ℝ) (f : State v U κ) :
    ⇑(position t f) =ᵐ[volume] fun x => f.1 (t,x) :=
  (snapshot_mem t f).coeFn_toLp

theorem position_inner (t : ℝ) (f g : State v U κ) :
    ⟪position t f, position t g⟫_ℂ = ∫ x : ℝ, star (f.1 (t,x)) * g.1 (t,x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [position_ae t f, position_ae t g] with x hx hy
  rw [hx, hy, RCLike.inner_apply', Complex.star_def]

theorem position_norm_sq (t : ℝ) (f : State v U κ) :
    ‖position t f‖^2 = ∫ x : ℝ, ‖f.1 (t,x)‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (position t f)).symm.trans
    ((position_inner t f f).trans (self_integral (fun x => f.1 (t,x))))

theorem position_charge (hk : κ ≠ 0) (t : ℝ) (f g : State v U κ) :
    ⟪position 0 f, position 0 g⟫_ℂ = pairing κ f.1 g.1 t :=
  (position_inner 0 f g).trans (form_eq hk t f g).symm

theorem position_bound (hv : v ≠ 0) (hu : Regular U) (t : ℝ) (f : State v U κ) :
    ‖position t f‖ ≤ Real.sqrt (constant κ t) * ‖position 0 f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (constant_pos κ t).le, position_norm_sq, position_norm_sq]
  exact observation_bound hv hu f.2.1 f.2.2 t

#print axioms position
#print axioms position_ae
#print axioms position_inner
#print axioms position_norm_sq
#print axioms position_charge
#print axioms position_bound
end ADM.Cone.KG.Observe
