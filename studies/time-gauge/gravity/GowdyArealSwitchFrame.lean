import GowdyArealSwitchAxis
import GowdyArealSum
import GowdyArealFree

/-! # Radiation frame on superpositions of log area and log scale -/
noncomputable section
namespace ADM.Gowdy.ArealSwitch
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealHilbert
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (e : Sign)

variable (F : ArealSum.Family E)

theorem frame_cont (x : Kin E) : Continuous (fun l => (F.D l).frame x) := by
  let V := fun l b => (F.D l).U 0 b
  have h (l : ℝ) (v : E) : Continuous (fun b => V l b v) := by
    have hc : Continuous (fun b : ℝ => ((0:ℝ),b,v)) := by fun_prop
    exact (F.D l).joint.comp hc
  have k (b : ℝ) (v : E) : Continuous (fun l => V l b v) := by
    have hc : Continuous (fun l : ℝ => (l,(0:ℝ),b,v)) := by fun_prop
    exact F.joint.comp hc
  have he (l : ℝ) : (F.D l).frame x = ArealSum.act (V l) (h l) x :=
    Lp.ext (((F.D l).frame_ae x).trans (ArealSum.act_ae _ _ _).symm)
  have hc := (ArealSum.act_joint V h k).comp
    (continuous_id.prodMk (continuous_const (y := x)))
  exact hc.congr fun l => (he l).symm

def frame : Op (Kin (Kin E)) :=
  ArealSum.act (fun l => (F.D l).frame) (frame_cont F)

theorem frame_ae (x : Kin (Kin E)) :
    ⇑(frame F x) =ᵐ[volume] fun l => (F.D l).frame (x l) :=
  ArealSum.act_ae (fun l => (F.D l).frame) (frame_cont F) x

theorem back_ae (x : Kin (Kin E)) :
    ⇑((frame F).symm x) =ᵐ[volume] fun l => (F.D l).frame.symm (x l) := by
  filter_upwards [frame_ae F ((frame F).symm x)] with l hl
  rw [LinearIsometryEquiv.apply_symm_apply] at hl
  exact (F.D l).frame.eq_symm_apply.mpr hl.symm

#print axioms frame_cont
#print axioms frame_ae
#print axioms back_ae

end ADM.Gowdy.ArealSwitch
