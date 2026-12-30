import HalfRelates
import HalfLapseBrackets

/-! # The normal constraint intertwines with multiplication, on the whole restricted domain -/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ Weight
open HalfFock (P)
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1100000

variable {v : Interaction} (r : Reference v)

theorem zero_operator (T : Module.End ℂ Wave) (hs : T seed = 0)
    (comm : ∀ a, Allowed v a → ∀ p : Space v, Relates r (br T (mult a) p.val) 0) :
    ∀ p : Space v, Relates r (T p.val) 0 := by
  refine Weight.induction (fun p => Relates r (T p.val) 0) ?_ ?_ ?_ ?_
  · change Relates r (T seed) 0
    rw [hs]
    exact Relates.zero r
  · intro p q h k
    rw [Submodule.coe_add,map_add]
    simpa only [add_zero] using h.add k
  · intro c p h
    rw [Submodule.coe_smul_of_tower,map_smul]
    simpa only [smul_zero] using h.scale c
  · intro a ha p hp
    obtain ⟨x,hx⟩ := Relates.label r ha
    have e := (comm a ha p).add (hx.insert hp)
    rw [br_apply,sub_add_cancel,mul_zero,add_zero] at e
    exact e

theorem first_order_zero (N : R) (a : L) (ha : Allowed v a) :
    ∀ p : Space v, Relates r (br (halfK N) (mult a) p.val) 0 := by
  apply zero_operator
  · rw [br_apply,mult_seed,halfK_atom,halfK_seed,map_zero,sub_zero]
  intro b hb p
  rw [halfK_double,LinearMap.smul_apply]
  have e := ((Relates.low r (ha.cross hb N)).insert (Relates.refl r p)).scale (-2)
  rwa [zero_mul,smul_zero] at e

theorem kinetic_zero (N : R) :
    ∀ p : Space v, Relates r (halfK N p.val) 0 :=
  zero_operator r _ (halfK_seed N) (first_order_zero r N)

def coordinateOp (N : R) : Module.End ℂ P where
  toFun p := HalfFock.field N * p
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

theorem op_apply (N : R) (p : P) : coordinateOp N p = HalfFock.field N * p := rfl

theorem op_commute (N M : R) :
    coordinateOp N * coordinateOp M = coordinateOp M * coordinateOp N := by
  apply LinearMap.ext
  intro p
  exact mul_left_comm _ _ _

variable {u : Interaction} {Λ : ℝ} (s : Reference (effective u Λ))

theorem potential_image (N : R) :
    Relates s (atom (halfU u Λ N)) (HalfFock.field N) := by
  rw [split_halfU,atom_add]
  have h := (Relates.low s (subleading_low N)).add
    (Relates.high s (a := generator (effective u Λ) N) rfl)
  rwa [zero_add] at h

theorem normal_map (N : R) : Descends s (halfH u Λ N) (coordinateOp N) := by
  intro p
  rw [halfH_base,LinearMap.add_apply]
  have h := (kinetic_zero s N p).add ((potential_image s N).insert (Relates.refl s p))
  rw [zero_add] at h
  exact h

theorem structure_zero (N M : R) :
    Descends s (Calculus.D (shiftBy metric.w N M)) 0 := by
  have h := ((normal_map s N).comp (normal_map s M)).sub
    ((normal_map s M).comp (normal_map s N))
  have e0 : coordinateOp M * coordinateOp N - coordinateOp M * coordinateOp N = 0 := by
    apply LinearMap.ext
    intro p
    rw [LinearMap.sub_apply,LinearMap.zero_apply,sub_self]
  rw [half_HH,op_commute,e0] at h
  have e := h.scale Complex.I⁻¹
  rw [smul_smul,inv_mul_cancel₀ Complex.I_ne_zero,one_smul] at e
  intro p
  have d := e p
  rwa [LinearMap.smul_apply,LinearMap.zero_apply,smul_zero] at d

#print axioms zero_operator
#print axioms first_order_zero
#print axioms kinetic_zero
#print axioms op_commute
#print axioms potential_image
#print axioms normal_map
#print axioms structure_zero
end ADM.Quantum.Half
