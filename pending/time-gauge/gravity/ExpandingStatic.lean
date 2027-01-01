import ExpandingVacuum
import HJTilt

/-! # Spatial invariance of the integrated Ricci and scalar phases -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open Filter
open scoped Topology

def Static (a : L) := ∀ X : Vec R, br (D X) (mult a) = 0

theorem static_of_rate {a : L}
    (h : ∀ (X : Vec R) (z : Q), pairing (region.mom z a) ((tangent X).X z) = 0) :
    Static a := by
  intro X
  have e : mult ((tangent X).S a) = mult 0 := by
    apply mult_by_value
    intro z
    rw [(tangent X).value,value_zero]
    exact h X z
  rw [D_mul,e,mult_zero,smul_zero]

theorem energy_static (u : Interaction) (X : Vec R) (z : Q) :
    pairing (region.mom z (energyDensity u 0)) ((tangent X).X z) = 0 := by
  have e := potential_transport u 0 1 X z
  rw [dir_one,normal,Region.normal_U,potentialDensity,potentialDensity,map_zero,map_one,
    zero_mul,one_mul,value_zero,neg_zero] at e
  exact e

theorem scalar_energy :
    energyDensity (Interaction.product Interaction.variableField Interaction.variableField) 0 =
    energyDensity (Interaction.const 0) 0 + square := by
  have e (u : Interaction) := Conformal.energy_split u 0
  rw [eq_sub_of_add_eq (e _),eq_sub_of_add_eq (e _),grad_eq,grad_eq]
  simp only [square,Interaction.product,Interaction.variableField,Interaction.const,
    constR,mul_zero,map_zero,zero_add,pow_two]
  ring

theorem static_square : Static square := by
  have he (u : Interaction) : Static (energyDensity u 0) := static_of_rate (energy_static u)
  intro X
  have e := he (Interaction.product Interaction.variableField Interaction.variableField) X
  rw [scalar_energy,mult_add,right_add,he,zero_add] at e
  exact e

theorem free_value {z : Q} (h : phi z = 0) :
    region.calculus.value z Conformal.curvature =
      -region.calculus.value z (energyDensity (Interaction.const 0) 0) := by
  have e := Conformal.energy_split (Interaction.const 0) 0
  rw [grad_eq] at e
  rw [show (Interaction.const 0).val = 0 from map_zero (algebraMap ℝ L)] at e
  simp only [constR,mul_zero,map_zero,zero_add] at e
  have he : energy z 0 0 = 0 := by simpa using energy_left z 0 0 0
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm,← HJ.value_add,e]
  change avg (region.read z _) = 0
  rw [map_mul (region.read z),read_energy,read_scalar,h,he,mul_zero,map_zero]

theorem free_rate (X : Vec R) {z : Q} (h : phi z = 0) :
    pairing (region.mom z Conformal.curvature) ((tangent X).X z) = 0 := by
  have e := (region.first_var z (energyDensity (.const 0) 0) ((tangent X).X z)).neg
  rw [energy_static,neg_zero] at e
  apply (region.first_var z Conformal.curvature ((tangent X).X z)).unique
  apply e.congr_of_eventuallyEq
  rw [tangent_X]
  filter_upwards [move_line z _ (Symbol.v_sym (g z) (phi z) X)] with t ht
  apply free_value
  change (region.move z _ t).val none = 0
  rw [ht,Pi.add_apply,Pi.smul_apply]
  change phi z + t • chart.dir X (phi z) = 0
  simp only [h,Electric.Chart.dir,map_zero,mul_zero,Finset.sum_const_zero,smul_zero,zero_add]

theorem static_curvature : Static Conformal.curvature := by
  apply static_of_rate
  intro X z
  have e := free_rate X (z := fixed z 0) rfl
  have he : (g (fixed z 0)).q = (g z).q := rfl
  rw [ricci_geom.mom he,tangent_X,pairing_unpack,unpack_pack,Symbol.v,Symbol.test,Symbol.contract,unpack,ricci_geom.no_scalar,
    zero_mul,add_zero] at e
  rw [tangent_X,pairing_unpack,unpack_pack,Symbol.v,Symbol.test,Symbol.contract,unpack,ricci_geom.no_scalar,zero_mul,add_zero]
  exact e

#print axioms energy_static
#print axioms scalar_energy
#print axioms static_square
#print axioms free_value
#print axioms free_rate
#print axioms static_curvature

end ADM.Quantum.Response
