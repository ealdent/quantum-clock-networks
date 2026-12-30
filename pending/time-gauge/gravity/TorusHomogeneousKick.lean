import TorusHomogeneousTrajectory
import TorusUniversalHessian

/-! # A strictly positive shear velocity from arbitrarily small initial momentum -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open TensorForm (Index)
open LatticeLift LatticeReduced
open LatticeAtlas (Free Sequence coefficient site)
open TorusModuli (Hom Input)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

open Clip.Universal (direction kinetic force_deriv center_value)
open TorusMetric

/-- The only free datum away from the reference point is the selected
homogeneous momentum. It is the shifted canonical momentum, not a lapse. -/
def datum (s : ℝ) (j : Fin 5) (p : ℝ) : State := ((s,0,0) : State) + p • direction j

theorem datum_eq (s : ℝ) (j : Fin 5) (p : ℝ) :
    datum s j p = (s,0,(p • (Pi.single j 1 : Hom),0)) := by
  simp [datum,direction,shearUnit,Prod.smul_mk,Prod.mk_add_mk]

@[simp] theorem datum_zero (s : ℝ) (j : Fin 5) : datum s j 0 = (s,0,0) := by simp [datum]

theorem datum_pure (s : ℝ) (j : Fin 5) (p : ℝ) : Pure (datum s j p) := by
  rw [datum_eq]
  exact ⟨rfl,rfl⟩

theorem datum_momentum (s : ℝ) (j : Fin 5) (p : ℝ) :
    (datum s j p).2.2.1 j = p := by simp [datum_eq]

theorem zero_gradient (u : Atlas s c) (j : Fin 5) :
    fderiv ℝ u.H (s,0,0) (direction j) = 0 := by
  let d := ((s,0,0) : State)
  have h0 : DifferentiableAt ℝ u.H (d + (0:ℝ) • direction j) := by
    simpa [d] using (u.analytic_H u.near.self_of_nhds).differentiableAt
  have hd := (Clip.Universal.line_deriv d (direction j) 0 h0).tendsto_slope_zero
  simp only [zero_smul,add_zero,zero_add,smul_eq_mul] at hd
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := (kinetic u j).mul ht
  rw [mul_zero] at hl
  refine tendsto_nhds_unique hd (hl.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  unfold d
  field_simp

/-- In log-scale time the factor in Hamilton's equations is -4/c.
Choosing momentum p = (-4/c) α makes the initial slope positive on both branches. -/
theorem velocity_deriv (u : Atlas s c) (j : Fin 5) :
    HasDerivAt (fun α : ℝ => u.velocity (datum s j (α * (-4/c))) (shearUnit j))
      ((-4/c)^2 * (2 * Real.exp (-(3*s)))) 0 := by
  have hd := force_deriv u j (s,0,0) (0 * (-4/c)) (by simpa using u.near.self_of_nhds)
  have hl := (hd.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).mul_const (-4/c))).const_mul (-4/c)
  simp only [zero_mul,zero_smul,add_zero,center_value,one_mul] at hl
  convert hl using 1
  ring

theorem positive_kick (u : Atlas s c) (j : Fin 5) :
    ∀ᶠ α : ℝ in 𝓝[>] 0, 0 < u.velocity (datum s j (α * (-4/c))) (shearUnit j) := by
  have hk : -4/c ≠ 0 := div_ne_zero (by norm_num) u.branch
  have hp : 0 < (-4/c)^2 * (2 * Real.exp (-(3*s))) := by positivity
  have h := (velocity_deriv u j).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  have hz : u.velocity (datum s j 0) (shearUnit j) = 0 := by
    rw [datum_zero,Atlas.velocity,← show direction j = (0,0,shearUnit j) from rfl,
      zero_gradient,mul_zero]
  filter_upwards [self_mem_nhdsWithin,h.eventually (lt_mem_nhds hp)] with α hα hv
  change 0 < α at hα
  simp only [zero_add,zero_mul,hz,sub_zero,smul_eq_mul] at hv
  exact pos_of_mul_pos_right hv (inv_nonneg.mpr hα.le)

theorem small_kick (u : Atlas s c) (j : Fin 5) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℝ, p ≠ 0 ∧ |p| < δ ∧ Ball s u.t (datum s j p) ∧
      0 < u.velocity (datum s j p) (shearUnit j) := by
  have ht : Tendsto (fun α : ℝ => α * (-4/c)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_id.mul continuous_const).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have he : Tendsto (datum s j) (𝓝 0) (𝓝 (s,0,0)) := by
    simpa only [datum_zero] using (show Continuous (datum s j) by unfold datum; fun_prop).tendsto 0
  have hd := (he.comp ht).eventually u.near
  have ha := ht.abs.eventually (gt_mem_nhds (by simpa using hδ : |(0:ℝ)| < δ))
  have hz : ∀ᶠ α : ℝ in 𝓝[>] 0, 0 < α := self_mem_nhdsWithin
  obtain ⟨α,hα,hv,hb,hm⟩ := (hz.and ((positive_kick u j).and (hd.and ha))).exists
  exact ⟨α * (-4/c),mul_ne_zero hα.ne' (div_ne_zero (by norm_num) u.branch),hm,hb,hv⟩

#print axioms velocity_deriv
#print axioms small_kick

end ADM.Quantum.TorusAtlas.Homogeneous
