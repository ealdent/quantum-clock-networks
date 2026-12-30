import JetWardRestricted
import HalfProjection
import WeightConstraint

/-! # A normalized amplitude for every interaction, including vanishing leading potential -/
noncomputable section
namespace ADM.Quantum.JetWard
open TorusSpace Wheeler HJ Half Weight
set_option synthInstance.maxHeartbeats 235000
set_option maxHeartbeats 1100000

/-- The common zero of all allowed coordinates respects all relations on actual waves.
No nonzero value of the effective potential is needed. -/
theorem zero_ok (v : Interaction) : Consistent (Allowed v) (fun _ => 0) := by
  intro p q hp hq h
  let t := Poly.add p (.mul (.lit (-1)) q)
  have ht : Poly.Uses Active t :=
    ⟨hp.weaken fun _ ha => ha.active,trivial,hq.weaken fun _ ha => ha.active⟩
  have e : ∀ z, Poly.ev (region.calculus.value z) t = 0 := by
    intro z
    simp [t,h z]
  have r := Poly.zero_scaled Half.count_relation t ht e (flat 0) 0
  simpa [t,← sub_eq_add_neg,sub_eq_zero] using r

private theorem silent_operator (v : Interaction) (T : Module.End ℂ Wave) (hs : T seed = 0)
    (hc : ∀ a, Allowed v a → ∀ p : Space v, Silent (zero_ok v) (br T (mult a) p.val)) :
    ∀ p : Space v, Silent (zero_ok v) (T p.val) := by
  refine Weight.induction (fun p => Silent (zero_ok v) (T p.val)) ?_ ?_ ?_ ?_
  · change Silent (zero_ok v) (T seed)
    rw [hs]
    exact ⟨(domain _).zero_mem,map_zero _⟩
  · intro p q h k
    rw [Submodule.coe_add,map_add]
    exact h.add k
  · intro c p h
    rw [Submodule.coe_smul_of_tower,map_smul]
    exact h.smul c
  · intro a ha p hp
    have e := (hc a ha p).add (Silent.of_mult (zero_ok v) ⟨ha,rfl⟩ hp.mem)
    rw [br_apply,sub_add_cancel] at e
    exact e

theorem silent_halfK (v : Interaction) (N : R) :
    ∀ p : Space v, Silent (zero_ok v) (halfK N p.val) := by
  apply silent_operator _ _ (halfK_seed N)
  intro a ha
  apply silent_operator
  · rw [br_apply,mult_seed,halfK_atom,halfK_seed,map_zero,sub_zero]
  intro b hb p
  rw [halfK_double,LinearMap.smul_apply]
  exact (Silent.of_mult (zero_ok v) ⟨Or.inl (ha.cross hb N),rfl⟩ p.property).smul _

variable (u : Interaction) (Λ : ℝ)

theorem silent_halfH (N : R) {p : Wave} (hp : p ∈ domain (Allowed (effective u Λ))) :
    Silent (zero_ok (effective u Λ)) (halfH u Λ N p) := by
  rw [halfH_base,split_halfU,mult_add,LinearMap.add_apply,LinearMap.add_apply]
  exact (silent_halfK _ N ⟨p,hp⟩).add
    ((Silent.of_mult _ ⟨Or.inl (subleading_low N),rfl⟩ hp).add
      (Silent.of_mult _ ⟨generator_allowed _ N,rfl⟩ hp))

theorem cyclic_allowed : cyclic u Λ ≤ domain (Allowed (effective u Λ)) :=
  cyclic_le u Λ (Weight.seed_mem _) (fun N _ hp => (silent_halfH u Λ N hp).mem)

def amplitude : Cyclic u Λ →ₗ[ℂ] ℂ :=
  (evalAt (zero_ok (effective u Λ))).comp (Submodule.inclusion (cyclic_allowed u Λ))

theorem amplitude_unit : amplitude u Λ (cyclicUnit u Λ) = 1 :=
  evalAt_seed (zero_ok (effective u Λ))

theorem amplitude_normal (N : R) (p : Cyclic u Λ) : amplitude u Λ (Hcyc u Λ N p) = 0 :=
  (silent_halfH u Λ N (cyclic_allowed u Λ p.property)).value _

#print axioms zero_ok
#print axioms silent_halfK
#print axioms silent_halfH
#print axioms cyclic_allowed
#print axioms amplitude_unit
#print axioms amplitude_normal
end ADM.Quantum.JetWard
