import TorusShearLiftFields

/-! # Generation of every fixed symmetric metric direction by unit-lapse contractions -/
noncomputable section
namespace ADM.Quantum.ShearLift
open TorusSpace Wheeler HJ NormalField
open NormalField.Erase (X base read_X X_at)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 1050000

variable {A B : Tensor R} {z : Q}

private theorem inverse_zero (z : Q) (hA : ADM.Sym A) :
    step (inverse A) z none = 0 := by rw [inverse_step z hA]; rfl

/-- First compute the actual vector bracket, before applying it to any wave. -/
theorem field_bracket (z : Q) (hA : ADM.Sym A) :
    region.fieldD z (X (inverse A)) (step squareDensity z) -
      region.fieldD z (X squareDensity) (step (inverse A) z) =
    (3:ℝ) • step (density A) z + (7/4:ℝ) • pack (A,0) := by
  funext j
  rw [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,Erase.d_left,
    X_weight _ hA,Erase.d_right z _ (inverse_zero z hA),inverse_volume z hA,
    ← read_X z (density A),X_density hA,X_inverse hA]
  apply eval_ext
  intro x
  have e := congrArg (eval x) (g z).volume
  rw [map_mul,map_one] at e
  have sub (a b : L) : region.read z (a-b) = region.read z a - region.read z b :=
    map_sub (region.read z) _ _
  have neg (a : L) : region.read z (-a) = -(region.read z a) := map_neg (region.read z) _
  have hr : region.read z (half L) = half R := (region.read z).commutes _
  simp only [constR,prescribed,sub,neg,hr,map_mul,map_ofNat,map_neg,map_add,map_smul,map_sub,
    Region.read_const,inverse_read,read_v,read_w,AlgHom.commutes,smul_eq_mul,
    Algebra.algebraMap_self,RingHom.id_apply]
  rw [show eval x (half R) = 1/2 from rfl]
  linear_combination (5/4 * (1/2 * eval x (pair A (g z).b) * eval x (region.read z (base j)) -
    eval x (pack (A,0) j))) * e

/-- The resulting integrated derivative already includes all spatial derivatives
of a nonconstant direction A appearing in the local density. -/
theorem gamma_translation (z : Q) (hA : ADM.Sym A) (a : L) :
    (4/7:ℝ) * (region.calculus.value z (Γ squareDensity (Γ (inverse A) a)) -
      region.calculus.value z (Γ (inverse A) (Γ squareDensity a)) -
      3 * region.calculus.value z (Γ (density A) a)) =
      avg (region.velocity z a (pack (A,0))) := by
  rw [Erase.antisymm,field_bracket z hA,map_add,map_smul,map_smul,gamma_step,
    region.euler,region.euler]
  simp only [smul_eq_mul]
  ring

theorem gamma_position (z : Q) (hA : ADM.Sym A) (B : Tensor R) :
    (4/7:ℝ) * (region.calculus.value z (Γ squareDensity (Γ (inverse A) (position B))) -
      region.calculus.value z (Γ (inverse A) (Γ squareDensity (position B))) -
      3 * region.calculus.value z (Γ (density A) (position B))) =
      avg (pair B A) := by
  rw [gamma_translation z hA,position_vel,project_pack _ hA,unpack_pack]

#print axioms field_bracket
#print axioms gamma_translation
#print axioms gamma_position

end ADM.Quantum.ShearLift
