import ConformalADM
import HJSpace

/-! # Descent to integrated observables

The first derivative is taken on the space of integrated tests using
the ADM momentum. The Stokes theorem here is the smooth torus identity.
-/
noncomputable section
namespace ADM.Quantum.Conformal
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open HJ

def action (f : L) : Module.End ℝ Integrated := directionAt (region.shift (field f))

theorem action_label (f a : L) : action f (ofLabel a) = ofLabel (Z f a) := by
  apply Subtype.ext
  funext z
  rw [action,directionAt_eval,momentumAt_label]
  exact (avg_Z z f a).symm

theorem integrated_sub (a b : L) :
    ofLabel (a-b) = ofLabel a - ofLabel b := map_sub ofLabel a b

theorem integrated_four (a : L) : ofLabel (4*a) = (4:ℝ) • ofLabel a := by
  have e : (4:ℝ) • a = 4 * a := by rw [Algebra.smul_def,map_ofNat]
  rw [← e,map_smul]

theorem integrated_lap (f : L) : ofLabel (lap f) = 0 := by
  apply Subtype.ext
  funext z
  change avg (region.read z (region.space.div (flux f))) = 0
  simp only [Electric.Chart.div,map_sum,Region.read_space,TorusSpace.stokes,
    Finset.sum_const_zero]

theorem action_curvature (f : L) : action f (ofLabel curvature) = ofLabel (f * curvature) := by
  rw [action_label,Z_curvature,integrated_sub,integrated_four,integrated_lap,smul_zero,sub_zero]

theorem integrated_polar (f h : L) :
    action f (action h (ofLabel curvature)) -
      action (f*h) (action 1 (ofLabel curvature)) -
      action (Z f h) (ofLabel curvature) =
      (4:ℝ) • ofLabel (region.space.dir (flux f) h) := by
  simp only [action_label]
  rw [← integrated_sub,← integrated_sub,← polar,polar_curvature,integrated_four]

theorem gradient_sym (f h : L) :
    region.space.dir (flux f) h = region.space.dir (flux h) f := by
  have hs : Sym metric.dens :=
    fun i j => congrArg (metric.v * ·) (metric.sb i j)
  change dot (applyVec metric.dens (grad region.space f)) (grad region.space h) =
    dot (applyVec metric.dens (grad region.space h)) (grad region.space f)
  rw [dot_comm,dot_sym hs,dot_comm]

theorem gradient_form (f h : L) :
    region.space.dir (flux f) h =
      ∑ i, ∑ j, metric.v * metric.b i j *
        region.space.d i f * region.space.d j h := by
  rw [gradient_sym f h]
  simp only [Electric.Chart.dir,flux,applyVec,grad,Metric.dens,Pi.smul_apply,
    smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem noGrad_half : NoGrad halfDensity := by
  intro f
  rw [Z_half,Z_half]
  ring

theorem noGrad_ratio : NoGrad ratio := by
  intro f
  rw [Z_ratio,Z_ratio]
  ring

theorem integrated_local_polar (f : L) {h : L} (hh : NoGrad h) :
    action f (action h (ofLabel curvature)) -
      action (f*h) (action 1 (ofLabel curvature)) -
      action (f * Z 1 h) (ofLabel curvature) =
      (4:ℝ) • ofLabel (region.space.dir (flux f) h) := by
  rw [← hh f,integrated_polar]

theorem integrated_extract :
    action halfDensity (action halfDensity (ofLabel curvature)) -
      action metric.v (action 1 (ofLabel curvature)) -
      (3/2:ℝ) • action metric.v (ofLabel curvature) =
      (4:ℝ) • ofLabel gradient := by
  simp only [action_label]
  rw [← map_smul,← integrated_sub,← integrated_sub,← extract,extract_curvature,integrated_four]

theorem integrated_mix :
    action metric.v (action ratio (ofLabel curvature)) -
      action (diag metric.q) (action 1 (ofLabel curvature)) +
      action (diag metric.q) (ofLabel curvature) =
      (4:ℝ) • ofLabel cross := by
  simp only [action_label]
  rw [← integrated_sub,← map_add,← mix,mix_curvature,integrated_four]

#print axioms action_label
#print axioms integrated_lap
#print axioms action_curvature
#print axioms integrated_polar
#print axioms gradient_form
#print axioms noGrad_half
#print axioms noGrad_ratio
#print axioms integrated_local_polar
#print axioms integrated_extract
#print axioms integrated_mix
end ADM.Quantum.Conformal
