import GowdyArealReductionIntegral
import GowdyCauchyGeometry

/-! # An exact boundary term on the inhomogeneous circle -/
noncomputable section
namespace ADM.Gowdy.ArealReduction
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open MeasureTheory Real
open scoped Interval Topology
open ArealCanonical (Q P E boundary)
open ArealForm (u)

open Set

/-- The integrated derivative is an actual derivative of the integrated
boundary term. Time positivity is local in the parameter. -/
theorem total_cont {f : Field} (hf : ContinuousOn f halfPlane) {a : ℝ} (ha : 0 < a) :
    ContinuousAt (fun t => total f t 0) a := by
  let F (t x : ℝ) := f (max t (a/2),x)
  have hc : Continuous (Function.uncurry F) :=
    hf.comp_continuous (show Continuous (fun p : ℝ × ℝ => (max p.1 (a/2),p.2)) by fun_prop)
      (fun _ => (half_pos ha).trans_le (le_max_right _ _))
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) hc 0 (0+2*π)
  apply hi.continuousAt.congr
  filter_upwards [lt_mem_nhds (half_lt_self ha)] with t ht
  simp only [F,total,max_eq_left ht.le]

theorem total_rate {f : Field} (hf : Smooth1 f) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun t => total f t 0) (total (dt f) a 0) a := by
  have hc : ∀ t ∈ Ioi 0, ContinuousAt (fun b => total (dt f) b 0) t :=
    fun _ ht => total_cont hf.dt_cont ht
  have hm := ContinuousAt.stronglyMeasurableAtFilter (μ:=volume) isOpen_Ioi hc a ha
  have hd := intervalIntegral.integral_hasDerivAt_right (a:=a)
    (IntervalIntegrable.refl) hm (hc a ha)
  refine (hd.add_const (total f a 0)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ha] with b hb
  exact (sub_eq_iff_eq_add.mp (total_difference hf ha hb 0))

namespace Path
variable {z : Path} {a ε : ℝ}

def counter (z : Path) (a : ℝ) := ∫ x in 0..2*π, z.density a x

theorem counter_rate (h : Smooth1 (Function.uncurry z.density)) (ha : 0 < a) :
    HasDerivAt z.counter (z.endForm a) a := by
  simpa only [total,zero_add,Function.uncurry,dt,endForm,endpoint,counter]
    using total_rate h ha

theorem exact_form (h : z.Valid a) (hε : ε^2 = 1)
    (hs : Smooth1 (Function.uncurry z.density)) (ha : 0 < a) :
    z.admForm ε a + ε * deriv z.counter a =
      z.waveForm ε a + z.scaleMomentum ε a * deriv z.L a -
        ε * z.hamiltonian ε a * deriv z.R a := by
  rw [(counter_rate hs ha).deriv]
  exact integrated h hε

end Path

#print axioms total_cont
#print axioms total_rate
#print axioms Path.counter_rate
#print axioms Path.exact_form

end ADM.Gowdy.ArealReduction
