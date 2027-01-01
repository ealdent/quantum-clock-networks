import DiffJetThree
import DiffJetTranslation

/-! # The chart of regular periodic lifts is a smooth periodic vector field -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

namespace Three
open TorusSpace

variable {a b : Field}

theorem Regular.compose (ha : Regular a) (hb : Regular b) :
    Regular (Three.compose b a) := by
  intro x
  rw [lift_compose,fderiv_comp _ ((lift_at b (lift a x) 1).differentiableAt (by norm_num))
    ((lift_at a x 1).differentiableAt (by norm_num))]
  exact (hb _).comp (ha _)

theorem Regular.smooth (ha : Regular a) : ContDiff ℝ ∞ (coordinate a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hf : ContDiffAt ℝ (∞+(8:ℕ)) (lift a) x :=
    (lift_smooth a).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have h := smooth_localTerm (r := ∞) (k := 4) (n := 8) hf (ha x) (by decide) (by decide)
  exact contDiffAt_const.add (axes.contDiff.contDiffAt.comp _ h)

theorem coordinate_period (a : Field) (i : Fin 3) :
    Function.Periodic (coordinate a) ((2 * Real.pi) • TorusSpace.axis i) := by
  intro x
  have h : Translates (lift a) (lift a) ((2 * Real.pi) • TorusSpace.axis i)
      ((2 * Real.pi) • TorusSpace.axis i) := fun y => lift_period a y i
  rw [coordinate,coordinate,h.localTerm (lift_at a x 8) (by decide) (by decide)]

def output (ha : Regular a) : Field := fun i =>
  ⟨fun x => coordinate a x i,contDiff_pi.mp ha.smooth i,
   fun j x => congrFun (coordinate_period a j x) i⟩

theorem output_apply (ha : Regular a) (x : Point) : vector (output ha) x = coordinate a x := rfl

/-- This equality of smooth fields contains only the two means and the displayed
finite tables once evaluated at x. -/
theorem output_change (ha : Regular a) (hb : Regular b) (x : Point) :
    vector (output (ha.compose hb) - output ha) x =
      mean (compose b a) - mean a +
      axes (shiftTable 4 8 (x,jets 4 (lift a) x,jets 8 (lift b) (lift a x))) := by
  rw [← change ha hb x]
  funext i
  exact map_sub (eval x) _ _

#print axioms Regular.compose
#print axioms Regular.smooth
#print axioms coordinate_period
#print axioms output_change
end Three
end ADM.DiffJet
