import ForcedAlgebra
import ForcedMetricPowers
import ForcedGap

/-! # A positive lower bound in the kinetic image forced by seven normal generators -/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler HJ Weight
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1000000

def squareLabel (a : L) := mult a (atom a)

theorem square_value (a : L) (z : Q) :
    (squareLabel a).val z = ((region.calculus.value z a ^ 2 : ℝ) : ℂ) := by
  rw [squareLabel,mult_apply,atom_apply,Complex.ofReal_pow,pow_two]

theorem inverse_image (i : I) :
    gravK 1 (squareLabel (diagInv i)) = (-5/4:ℂ) • atom (diagSq i) := by
  have e := gamma_diag i
  rw [pairAt_label] at e
  have d : atom (γ 1 (diagInv i) (diagInv i)) = (5/8:ℂ) • atom (diagSq i) := by
    apply Subtype.ext
    funext z
    have eq : region.calculus.value z (γ 1 (diagInv i) (diagInv i)) =
        (5/8:ℝ) * region.calculus.value z (diagSq i) :=
      congrFun (congrArg Subtype.val e) z
    rw [atom_apply,eq,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,atom_apply]
    push_cast
    rfl
  rw [squareLabel,kinetic_product,d,smul_smul,show (-2:ℂ)*(5/8) = -5/4 by norm_num]

def witness : Wave := (4/3:ℂ) • squareLabel metric.v -
  (4/5:ℂ) • ∑ i : I, squareLabel (diagInv i)

def testValue (z : Q) : ℝ := 4/3 * region.calculus.value z metric.v ^ 2 -
  4/5 * ∑ i : I, region.calculus.value z (diagInv i) ^ 2

def response (z : Q) : ℝ :=
  region.calculus.value z metric.v + ∑ i : I, region.calculus.value z (diagSq i)

theorem witness_value (z : Q) : witness.val z = (testValue z : ℂ) := by
  rw [witness,Submodule.coe_sub,Pi.sub_apply,Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    Submodule.coe_sum,Finset.sum_apply]
  simp only [square_value,testValue]
  push_cast
  rfl

theorem witness_image :
    gravK 1 witness = atom metric.v + ∑ i : I, atom (diagSq i) := by
  rw [witness,map_sub,map_smul,map_smul,map_sum,show gravK 1 (squareLabel metric.v) =
    (3/4:ℂ) • atom metric.v by rw [squareLabel,volume_test,smeared_one]]
  simp only [inverse_image,← Finset.smul_sum,smul_smul]
  norm_num

theorem image_value (z : Q) : (gravK 1 witness).val z = (response z : ℂ) := by
  rw [witness_image,Submodule.coe_add,Pi.add_apply,Submodule.coe_sum,Finset.sum_apply]
  simp [response,atom_apply]

theorem image_floor (z : Q) : 4 ≤ ((gravK 1 witness).val z).re := by
  rw [image_value,Complex.ofReal_re]
  exact gap z

namespace Core
variable {u : Interaction} {Λ : ℝ} {W : Submodule ℂ Wave} (h : Core u Λ W)
include h

theorem square_mem {a : L} (ha : atom a ∈ W) : squareLabel a ∈ W := by
  rw [squareLabel,← waveMul_atom]
  exact h.product ha ha

theorem witness_mem : witness ∈ W :=
  W.sub_mem (W.smul_mem _ (h.square_mem h.volume))
    (W.smul_mem _ (Submodule.sum_mem _ fun i _ => h.square_mem (h.inverse i)))

theorem image_mem : gravK 1 witness ∈ W :=
  h.kinetic (h.normal 1 (Or.inl rfl)) h.witness_mem

end Core

#print axioms inverse_image
#print axioms witness_value
#print axioms witness_image
#print axioms image_value
#print axioms image_floor
#print axioms Core.witness_mem
#print axioms Core.image_mem
end ADM.Quantum.Forced
