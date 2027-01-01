import DeSitterWickRealization

/-! # Free transport of the common core to the position chart at the interaction time -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)


variable (e : Catalog) (c t r : ℝ)

theorem evolved (x : fixed e) :
    evolution e c t r (onFixed e c t x) = onFixed e c r x := by
  change onFixed e c r ((onFixed e c t).symm (onFixed e c t x)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem transport_core (x : core e c t) : evolution e c t r x.val ∈ core e c r := by
  refine core_induction e c t (P := fun x => evolution e c t r x.val ∈ core e c r) x ?_ ?_ ?_ ?_
  · intro w
    change evolution e c t r (onFixed e c t _) ∈ _
    rw [evolved]
    exact prepared_mem _ _ _ _
  · simp
  · intro a b ha hb
    rw [Submodule.coe_add,map_add]
    exact Submodule.add_mem _ ha hb
  · intro z a ha
    rw [Submodule.coe_smul_of_tower,map_smul]
    exact Submodule.smul_mem _ z ha

def carry : ↥(core e c t) →ₗ[ℂ] ↥(core e c r) :=
  ((evolution e c t r).toLinearEquiv.toLinearMap.comp (core e c t).subtype).codRestrict _
    (transport_core e c t r)

theorem carry_test (w : Balanced e) : carry e c t r (test e c t w) = test e c r w :=
  Subtype.ext (evolved e c t r _)

theorem returned_local (B : Coeffs e) (g : Ordered e) (x : core e c t) :
    evolution e c r t (localOp e c r B g (carry e c t r x)) = localOp e c t B g x := by
  refine core_induction e c t (P := fun x =>
    evolution e c r t (localOp e c r B g (carry e c t r x)) = localOp e c t B g x) x ?_ ?_ ?_ ?_
  · intro w
    rw [carry_test,local_test,local_test,hit,hit,evolved]
  · simp
  · intro a b ha hb
    simp only [map_add,ha,hb]
  · intro z a ha
    simp only [map_smul,ha]

def interaction (s : Finset Site) (x : core e c t) : fixed e :=
  evolution e c r t (truncate e c r (instantaneous e c r) s (carry e c t r x))

theorem interaction_eq (s : Finset Site) (x : core e c t) :
    interaction e c t r s x = truncate e c t (instantaneous e c r) s x := by
  simp only [interaction,truncate,LinearMap.sum_apply,map_sum,returned_local]

theorem interaction_vertex (s : Finset Site) (x : core e c t) :
    (interaction e c t r s x).val =
      evolve e c r t (∑ g ∈ cutoff e s, einstein e c r g.val (carry e c t r x)) := by
  rw [interaction,evolution_val,cutoff_instantaneous]

#print axioms transport_core
#print axioms returned_local
#print axioms interaction_eq
#print axioms interaction_vertex
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
