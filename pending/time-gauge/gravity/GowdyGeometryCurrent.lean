import GowdyGeometryPeriod

/-!
# Regularity of the Gowdy constraint current

The energy and flux are C¹ on t > 0. In particular the continuous source
needed to integrate their compatibility law follows from C² of the wave.
-/

noncomputable section
namespace ADM.Gowdy
open MeasureTheory Filter Set
open scoped Topology Interval
set_option maxHeartbeats 700000

def Smooth1 (f : Field) : Prop := ∀ p : ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ 1 f p

variable {f : Field}

private theorem t_line {p : ℝ × ℝ} (h : DifferentiableAt ℝ f p) :
    HasDerivAt (fun u => f (u,p.2)) (fderiv ℝ f p (1,0)) p.1 :=
  h.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))

private theorem x_line {p : ℝ × ℝ} (h : DifferentiableAt ℝ f p) :
    HasDerivAt (fun y => f (p.1,y)) (fderiv ℝ f p (0,1)) p.2 :=
  h.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))

theorem Smooth2.first_t (h : Smooth2 f) : Smooth1 (dt f) := by
  intro p hp
  have e : dt f =ᶠ[𝓝 p] fun q => fderiv ℝ f q (1,0) := by
    filter_upwards [halfPlane_open.mem_nhds (show p ∈ halfPlane from hp)] with q hq
    exact (t_line ((h.at_point q hq).differentiableAt (by norm_num))).deriv
  exact (((h.at_point p hp).fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiffAt_const (c := (1,0)))).congr_of_eventuallyEq e

theorem Smooth2.first_x (h : Smooth2 f) : Smooth1 (dx f) := by
  intro p hp
  have e : dx f =ᶠ[𝓝 p] fun q => fderiv ℝ f q (0,1) := by
    filter_upwards [halfPlane_open.mem_nhds (show p ∈ halfPlane from hp)] with q hq
    exact (x_line ((h.at_point q hq).differentiableAt (by norm_num))).deriv
  exact (((h.at_point p hp).fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiffAt_const (c := (0,1)))).congr_of_eventuallyEq e

theorem Smooth2.energy_smooth (h : Smooth2 f) : Smooth1 (energy f) := by
  intro p hp
  exact (contDiffAt_fst.div_const 2).mul (((h.first_t p hp).pow 2).add ((h.first_x p hp).pow 2))

theorem Smooth2.flux_smooth (h : Smooth2 f) : Smooth1 (flux f) := by
  intro p hp
  exact (contDiffAt_fst.mul (h.first_t p hp)).mul (h.first_x p hp)

theorem Smooth1.t (h : Smooth1 f) (p : ℝ × ℝ) (hp : 0 < p.1) :
    HasDerivAt (fun u => f (u,p.2)) (dt f p) p.1 :=
  (t_line ((h p hp).differentiableAt le_rfl)).differentiableAt.hasDerivAt

theorem Smooth1.x (h : Smooth1 f) (p : ℝ × ℝ) (hp : 0 < p.1) :
    HasDerivAt (fun y => f (p.1,y)) (dx f p) p.2 :=
  (x_line ((h p hp).differentiableAt le_rfl)).differentiableAt.hasDerivAt

theorem Smooth1.dt_cont (h : Smooth1 f) : ContinuousOn (dt f) halfPlane := by
  intro p hp
  have e : dt f =ᶠ[𝓝 p] fun q => fderiv ℝ f q (1,0) := by
    filter_upwards [halfPlane_open.mem_nhds hp] with q hq
    exact (t_line ((h q hq).differentiableAt le_rfl)).deriv
  exact ((((h p hp).fderiv_right (m := 0) (by simp)).clm_apply
    (contDiffAt_const (c := (1,0)))).continuousAt.congr_of_eventuallyEq e).continuousWithinAt

theorem Smooth1.dx_cont (h : Smooth1 f) : ContinuousOn (dx f) halfPlane := by
  intro p hp
  have e : dx f =ᶠ[𝓝 p] fun q => fderiv ℝ f q (0,1) := by
    filter_upwards [halfPlane_open.mem_nhds hp] with q hq
    exact (x_line ((h q hq).differentiableAt le_rfl)).deriv
  exact ((((h p hp).fderiv_right (m := 0) (by simp)).clm_apply
    (contDiffAt_const (c := (0,1)))).continuousAt.congr_of_eventuallyEq e).continuousWithinAt

theorem Smooth1.cont (h : Smooth1 f) : ContinuousOn f halfPlane :=
  fun p hp => (h p hp).continuousAt.continuousWithinAt

variable {t s : ℝ}

theorem space_cont (h : ContinuousOn f halfPlane) (ht : 0 < t) :
    Continuous (fun x => f (t,x)) :=
  continuous_iff_continuousAt.mpr fun x =>
    (h.continuousAt (halfPlane_open.mem_nhds (show (t,x) ∈ halfPlane from ht))).comp
      (continuousAt_const.prodMk_nhds continuousAt_id)

theorem time_cont (h : ContinuousOn f halfPlane) (x : ℝ) :
    ContinuousOn (fun u => f (u,x)) (Ioi 0) :=
  h.comp (continuous_id.continuousOn.prodMk continuousOn_const) fun _ hu => hu

theorem time_integrable (h : ContinuousOn f halfPlane) (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    IntervalIntegrable (fun u => f (u,x)) volume s t :=
  ((time_cont h x).mono (fun _ hu => time_pos hs ht hu)).intervalIntegrable

#print axioms Smooth2.first_t
#print axioms Smooth2.first_x
#print axioms Smooth2.energy_smooth
#print axioms Smooth2.flux_smooth
#print axioms Smooth1.dt_cont
#print axioms Smooth1.dx_cont

end ADM.Gowdy
