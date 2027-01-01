import TorusShearLiftWave
import NormalForceInstance

/-! # The shear derivative follows from five principal-symbol tests on a common domain -/
noncomputable section
namespace ADM.Quantum.ShearLift
open TorusSpace Wheeler HJ NormalField
open NormalField.Erase (X base read_X X_at)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 1050000

variable {A B : Tensor R} {z : Q}

open NormalField.Erase (push push_label)

theorem integrated (hA : ADM.Sym A) (a : L) :
    (4/7:ℝ) • (push squareDensity (push (inverse A) (ofLabel a)) +
      (-1:ℝ) • push (inverse A) (push squareDensity (ofLabel a)) +
      (-3:ℝ) • push (density A) (ofLabel a)) = ofLabel ((shiftA A).S a) := by
  apply Subtype.ext
  funext z
  simp only [push_label,Submodule.coe_smul_of_tower,Submodule.coe_add,Pi.add_apply,Pi.smul_apply,
    ofLabel_eval,smul_eq_mul,shiftA_value]
  rw [← gamma_translation z hA]
  ring

theorem translation_position (hA : ADM.Sym A) (B : Tensor R) :
    ofLabel ((shiftA A).S (position B)) = avg (pair B A) • ofLabel 1 := by
  apply Subtype.ext
  funext z
  rw [ofLabel_eval,shiftA_value,position_vel,project_pack _ hA,unpack_pack]
  change _ = avg (pair B A) * avg (region.read z 1)
  rw [map_one,avg_one,mul_one]

theorem translation_inverse (hA : ADM.Sym A) (B : Tensor R) :
    ofLabel ((shiftA A).S (inverse B)) =
      ofLabel (-pair (fixed B) (both metric.b (fixed A))) := by
  apply (ofLabel_eq _ _).mpr
  intro z
  rw [shiftA_value,inverse_vel,project_pack _ hA,unpack_pack]
  change _ = avg (region.read z (-pair _ _))
  have neg (a : L) : region.read z (-a) = -(region.read z a) := map_neg (region.read z) _
  simp only [neg,fixed,pair,both,map_sum,map_mul,read_b,Region.read_const]

variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {R₀ : Positions D} {K F G C Y : Op D} {x : Integrated}

/-- Each test is the ordinary half double commutator on just one integrated
reading when it acts. The readings after each first step are produced, not assumed. -/
structure Tests (ρ : Positions D) (K F G C : Op D) (A : Tensor R) (x : Integrated) : Prop where
  left : ρ.differentiates K F squareDensity x
  right : ρ.differentiates K G (inverse A) x
  mixedL : ρ.differentiates K F squareDensity (push (inverse A) x)
  mixedR : ρ.differentiates K G (inverse A) (push squareDensity x)
  last : ρ.differentiates K C (density A) x

theorem actual_tests (u : Interaction) (Λ : ℝ) (A : Tensor R) (x : Integrated) :
    Tests wavePositions (H u Λ 1) (mult squareDensity) (mult (inverse A))
      (mult (density A)) A x :=
  ⟨wave_differentiates _ _ _ _,wave_differentiates _ _ _ _,wave_differentiates _ _ _ _,
    wave_differentiates _ _ _ _,wave_differentiates _ _ _ _⟩

private theorem vary {p : L} (d : R₀.differentiates K F p x) (h : R₀.acts x Y) :
    R₀.acts (push p x) (move (rate K F) Y) := by
  rw [rate,smul_move]
  exact d Y h

private theorem sub_move (U V W : Op D) : move (U-V) W = move U W - move V W := by
  simp only [move,sub_mul,mul_sub,smul_sub]
  abel

theorem Tests.action {a : L} (t : Tests R₀ K F G C A (ofLabel a))
    (hA : ADM.Sym A) (h : R₀.acts (ofLabel a) Y) :
    R₀.acts (ofLabel ((shiftA A).S a)) (move (generate K F G C) Y) := by
  have l := vary t.mixedL (vary t.right h)
  have r := vary t.mixedR (vary t.left h)
  have m := vary t.last h
  have e := R₀.scale (4/7) (R₀.add (R₀.add l (R₀.scale (-1) r)) (R₀.scale (-3) m))
  rw [integrated hA] at e
  push_cast at e
  rw [generate,smul_move,sub_move,smul_move,move_move]
  convert e using 1
  module

theorem Tests.position {B : Tensor R} (t : Tests R₀ K F G C A (ofLabel (ShearLift.position B)))
    (hA : ADM.Sym A) (h : R₀.acts (ofLabel (ShearLift.position B)) Y) :
    move (generate K F G C) Y = (avg (pair B A):ℂ) • (1 : Op D) := by
  have g := t.action hA h
  rw [translation_position hA] at g
  exact R₀.single g (R₀.scale _ R₀.unit)

theorem Tests.inverse {B : Tensor R} (t : Tests R₀ K F G C A (ofLabel (ShearLift.inverse B)))
    (hA : ADM.Sym A) (h : R₀.acts (ofLabel (ShearLift.inverse B)) Y) :
    R₀.acts (ofLabel (-pair (fixed B) (both metric.b (fixed A)))) (move (generate K F G C) Y) := by
  rw [← translation_inverse hA]
  exact t.action hA h

theorem generate_sym {j : D →ₗ[ℂ] E} (k : NormalField.Sym j K) (f : NormalField.Sym j F)
    (g : NormalField.Sym j G) (c : NormalField.Sym j C) :
    NormalField.Sym j (generate K F G C) := by
  have a {T : Op D} (t : NormalField.Sym j T) : NormalField.Sym j (rate K T) :=
    (k.move t).scale _ (by simp [map_ofNat])
  rw [generate,sub_eq_add_neg,← neg_smul]
  exact (((a f).move (a g)).add ((a c).scale _ (by simp [map_ofNat]))).scale _ (by simp [map_ofNat])

#print axioms translation_position
#print axioms translation_inverse
#print axioms actual_tests
#print axioms Tests.action
#print axioms Tests.position
#print axioms Tests.inverse
#print axioms generate_sym

end ADM.Quantum.ShearLift
