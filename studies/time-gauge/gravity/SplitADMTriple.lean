import SplitADMProbe
import SplitADMMoving
import SplitADMVelocity

/-!
The three-normal bracket with a varying structure function. All formulas
remain polynomial on the full field space. The second term records the
variation of the shift inside the generator.
-/

noncomputable section
namespace ADM.SplitADM
open SplitLimit TorusSpace Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def three (f m u : R) : SplitLimit.Tree Slot := .fork (.fork (C f) (C m)) (C u)

def betaAt (x : Data) (f m : R) := beta chart (metric x) f m

def betaAlong (x : Data) (f m u : R) :=
  betaRate (metric x) (qdot (metric x) (momentum x) u) f m

theorem CCC (x : Data) (f m u : R) :
    (three f m u).continuum x =
      gen (normal (lapseRate (betaAt x f m) u)) x + gen (shift (betaAlong x f m u)) x := by
  rw [three, CC_inside]
  change pb (betaShift f m) (normal u) x = _
  rw [beta_bracket, normal_velocity, project_eq (qdot_sym (metric_sym x) (momentum_sym x) u)]
  exact congrArg (· + gen (shift (betaAlong x f m u)) x) (congrFun (DC (betaAt x f m) u) x)

theorem CCD (x : Data) (f m : R) (X : Vec R) :
    (Tree.fork (.fork (C f) (C m)) (D X)).continuum x =
      gen (shift (chart.br (betaAt x f m) X)) x +
      gen (shift (betaRate (metric x) (lie chart X (metric x)) f m)) x := by
  rw [CC_inside]
  change pb (betaShift f m) (shift X) x = _
  rw [beta_bracket, shift_p, project_eq (lie_sym _ _ _ (metric_sym x)), shift_shift]
  rfl

theorem CCC_limit (x : Data) (f m u : R) :
    Tendsto (fun n => poisson (poisson ((normal f).grid n) ((normal m).grid n))
      ((normal u).grid n) (restrict n x)) atTop
      (𝓝 (gen (normal (lapseRate (betaAt x f m) u)) x + gen (shift (betaAlong x f m u)) x)) := by
  rw [← CCC]
  exact (three f m u).limit x

namespace Probe

theorem correction :
    gen (shift (betaRate (iso 1) delta 1 (sn 0))) (data 1) = -14 := by
  have h := beta_bracket (data 1) 1 (sn 0) traceP
  have he : metric (data 1) = iso 1 := metric_bundle
    (fun i j => congrArg (constR R 1 * ·) (delta_sym i j)) wave
  rw [trace_p, project_eq delta_sym, he, trace_beta,
    show shift (beta chart (iso 1) 1 (sn 0)) = fixed from rfl, trace_fixed] at h
  norm_num at h
  linarith

end Probe

#print axioms CCC
#print axioms CCD
#print axioms CCC_limit
#print axioms Probe.correction

end ADM.SplitADM
