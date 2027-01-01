import TwoIdeal

/-! # Every kinetic image belongs to the low ideal -/
noncomputable section
namespace ADM.Quantum.Two
open TorusSpace Wheeler HJ Weight
open Half (halfK halfK_atom halfK_seed)
set_option synthInstance.maxHeartbeats 235000
set_option maxHeartbeats 1050000

variable {u : Interaction}

theorem into_ideal (T : Module.End ℂ Wave) (hs : T seed = 0)
    (comm : ∀ a, Admits u a → ∀ p : Test u, br T (mult a) p.val ∈ ideal u) :
    ∀ p : Test u, T p.val ∈ ideal u := by
  refine Weight.induction (fun p => T p.val ∈ ideal u) ?_ ?_ ?_ ?_
  · change T seed ∈ ideal u
    rw [hs]
    exact (ideal u).zero_mem
  · intro p q h k
    rw [Submodule.coe_add,map_add]
    exact (ideal u).add_mem h k
  · intro b p h
    rw [Submodule.coe_smul_of_tower,map_smul]
    exact (ideal u).smul_mem b h
  · intro a ha p hp
    have e := (ideal u).add_mem (comm a ha p) (ideal_closed ha hp)
    rwa [br_apply,sub_add_cancel] at e

theorem first_order_ideal (N : R) (a : L) (ha : Admits u a) :
    ∀ p : Test u, br (halfK N) (mult a) p.val ∈ ideal u := by
  apply into_ideal
  · rw [br_apply,mult_seed,halfK_atom,halfK_seed,map_zero,sub_zero]
  intro b hb p
  rw [Half.halfK_double,LinearMap.smul_apply]
  exact (ideal u).smul_mem _ (atom_ideal (ha.cross hb N) p)

theorem kinetic_ideal (N : R) : ∀ p : Test u, halfK N p.val ∈ ideal u :=
  into_ideal _ (halfK_seed N) (first_order_ideal N)

theorem kinetic_zero (r : Independent u) (c : ℝ) (N : R) (p : Test u) :
    Image r c (halfK N p.val) 0 := image_zero r c (kinetic_ideal N p)

#print axioms into_ideal
#print axioms first_order_ideal
#print axioms kinetic_ideal
#print axioms kinetic_zero
end ADM.Quantum.Two
