import GowdyArealSwitchFrame

/-! # Unitary clock motion transports both area and radiation -/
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

open ArealFree (lift lift_ae lift_comp lift_joint)
variable (F : ArealSum.Family E)

/-- The new evolution translates log area and transports radiation along
the intervening area interval. -/
def step (d : ℝ) : Op (Kin (Kin E)) :=
  (frame F).symm.trans ((lift (shift d)).trans (frame F))

theorem step_apply (d : ℝ) (x : Kin (Kin E)) :
    step F d x = frame F (lift (shift d) ((frame F).symm x)) := rfl

theorem step_ae (d : ℝ) (x : Kin (Kin E)) :
    ⇑(step F d x) =ᵐ[volume] fun l => (F.D l).W d (x l) := by
  refine (frame_ae F (lift (shift d) ((frame F).symm x))).trans ?_
  filter_upwards [lift_ae (shift d) ((frame F).symm x),back_ae F x] with l hl hb
  rw [hl,hb]
  rfl

theorem step_transport (d : ℝ) (x : Kin (Kin E)) :
    ∀ᵐ l : ℝ, ⇑(step F d x l) =ᵐ[volume]
      fun b => (F.D l).U (b-d) b (x l (b-d)) := by
  filter_upwards [step_ae F d x] with l hl
  rw [hl]
  exact (F.D l).W_ae d (x l)

theorem step_zero (x : Kin (Kin E)) : step F 0 x = x := by
  apply Lp.ext
  refine (step_ae F 0 x).trans ?_
  exact Eventually.of_forall (fun l => (F.D l).W_zero (x l))

theorem step_add (a b : ℝ) (x : Kin (Kin E)) :
    step F (a+b) x = step F a (step F b x) := by
  apply Lp.ext
  filter_upwards [step_ae F (a+b) x,step_ae F a (step F b x),step_ae F b x]
    with l h h' h''
  rw [h,h',h'',(F.D l).W_add]

theorem step_joint : Continuous (fun z : ℝ × Kin (Kin E) => step F z.1 z.2) := by
  have h (v : Kin E) : Continuous (fun d => shift d v) :=
    shift_joint.comp (continuous_id.prodMk continuous_const)
  have hq : Continuous (fun z : ℝ × Kin (Kin E) => (z.1,(frame F).symm z.2)) :=
    continuous_fst.prodMk ((frame F).symm.continuous.comp continuous_snd)
  have c := (frame F).continuous.comp ((lift_joint shift h).comp hq)
  exact c

def evolution : Dynamics (Kin (Kin E)) where
  U q r := step F (e.val*(r-q))
  self q x := by rw [sub_self,mul_zero,step_zero]
  comp q r s x := by
    rw [←step_add,show e.val*(s-r)+e.val*(r-q)=e.val*(s-q) by ring]
  joint := by
    have h : Continuous (fun z : ℝ × ℝ × Kin (Kin E) => (e.val*(z.2.1-z.1),z.2.2)) :=
      (continuous_const.mul (continuous_snd.fst.sub continuous_fst)).prodMk continuous_snd.snd
    have hc := (step_joint F).comp h
    exact hc

theorem area_translate (d : ℝ) (x : Kin (Kin E)) :
    ∀ᵐ l : ℝ, ∀ᵐ b : ℝ, ‖step F d x l b‖ = ‖x l (b-d)‖ := by
  filter_upwards [step_transport F d x] with l hl
  filter_upwards [hl] with b hb
  rw [hb,LinearIsometryEquiv.norm_map]

#print axioms step_apply
#print axioms step_ae
#print axioms step_transport
#print axioms step_zero
#print axioms step_add
#print axioms step_joint
#print axioms evolution
#print axioms area_translate

end ADM.Gowdy.ArealSwitch
