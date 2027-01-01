import GowdyArealSwitchMotion

/-! # Trade the log-area slice for a slice of the quantum clock -/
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

open ArealFree (lift lift_ae lift_comp)
variable (F : ArealSum.Family E)

def view (q : ℝ) : Op (Kin (Kin E)) :=
  (lift (changeAxis e q)).trans (frame F)

theorem apply_view (q : ℝ) (x : Kin (Kin E)) :
    view e F q x = frame F (lift (changeAxis e q) x) := rfl

theorem axis_shift (q r : ℝ) (x : Kin E) :
    shift (e.val*(r-q)) (changeAxis e q x) = changeAxis e r x := by
  change shift (e.val*(r-q)) (shift (e.val*q) (reverseAxis e x)) =
    shift (e.val*r) (reverseAxis e x)
  rw [←shift_add,show e.val*(r-q)+e.val*q=e.val*r by ring]

theorem move (q r : ℝ) (x : Kin (Kin E)) :
    (evolution e F).U q r (view e F q x) = view e F r x := by
  change step F (e.val*(r-q)) (view e F q x) = _
  rw [step_apply,apply_view,LinearIsometryEquiv.symm_apply_apply,lift_comp (axis_shift e q r)]
  rfl

theorem matrix (q : ℝ) (x : Kin (Kin E)) :
    ∀ᵐ l : ℝ, ⇑(view e F q x l) =ᵐ[volume]
      fun b => (F.D l).U 0 b (x l (q-e.val*b)) := by
  filter_upwards [frame_ae F (lift (changeAxis e q) x),lift_ae (changeAxis e q) x]
    with l h h'
  rw [apply_view,h,h']
  refine ((F.D l).frame_ae _).trans ?_
  filter_upwards [axis_ae e q (x l)] with b hb
  rw [hb]

#print axioms apply_view
#print axioms axis_shift
#print axioms move
#print axioms matrix

end ADM.Gowdy.ArealSwitch
