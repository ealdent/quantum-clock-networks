import ClockFlow.InnerMass

/-! An actual integral against the extremal density defines a positive
reading functional. Its centered primitive encodes both boundary atoms. -/
noncomputable section
namespace ClockFlow.Interval.Model
open Real MeasureTheory
variable {s a b : ℝ}

def law (p : Model s a b) : Reading a b where
  ν :=
    { toFun := fun f => ∫ x in (0:ℝ)..1, density s a x * f x
      map_add' f g := by
        simp only [ContinuousMap.add_apply,mul_add]
        exact intervalIntegral.integral_add ((p.density_cont.mul f.continuous).intervalIntegrable 0 1)
          ((p.density_cont.mul g.continuous).intervalIntegrable 0 1)
      map_smul' c f := by
        simp only [ContinuousMap.smul_apply,RingHom.id_apply,smul_eq_mul]
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ => mul_left_comm _ _ _ }
  pos f h := intervalIntegral.integral_nonneg zero_le_one fun x hx =>
    mul_nonneg (p.density_pos x).le (h x hx)
  mass := by simp [p.interior_mass]
  left := p.left
  right := p.right

variable (p : Model s a b)

def rateField (p : Model s a b) (f : Field) : Field :=
  ⟨fun x => density s a x * f x,p.density_cont.mul f.continuous⟩
def flux (p : Model s a b) (f : Field) :=
  ContinuousMap.const ℝ (a*f 0) + primitive (p.rateField f)

theorem flux_jet (f : Field) : Jet (p.flux f) (p.rateField f) := fun x =>
  (primitive_jet (p.rateField f) x).const_add (a*f 0)

theorem flux_left (f : Field) : p.flux f 0 = a*f 0 := by simp [flux,primitive]
theorem flux_right {f : Field} (h : p.law.mean f = 0) : p.flux f 1 = -b*f 1 := by
  change p.law.ν f + a*f 0+b*f 1 = 0 at h
  change a*f 0 + p.law.ν f = -b*f 1
  linarith

theorem left_rule (s a : ℝ) :
    a * shape s a 0 * velocity s a 0 = -densityFactor s a := by
  simp [shape,velocity,mode,partner,ch,sh,optimalCenter,densityFactor]
  ring

include p in
theorem right_rule : b * shape s a 1 * velocity s a 1 = densityFactor s a := by
  have h := right_flux p.sat (r := optimalCenter s a) rfl
  simp only [shape,velocity,mode,partner,ContinuousMap.smul_apply,smul_eq_mul,
    ContinuousMap.add_apply,sh,ch,ContinuousMap.coe_mk,mul_one]
  calc
    _ = -a*optimalCenter s a*s := by linear_combination s*h
    _ = _ := by unfold optimalCenter densityFactor; ring

end ClockFlow.Interval.Model
