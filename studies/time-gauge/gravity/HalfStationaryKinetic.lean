import HalfStationarySurface

/-!
# Kinetic terms on domains with strictly lower pair contractions

The proof applies to arbitrary spaces of labels closed under insertion
of negative weights. The annihilating map need not be a character.
-/
noncomputable section
namespace ADM.Quantum.Stationary
open TorusSpace Wheeler HJ Weight
open Half (generator Low halfK)
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000

structure Lowering (G : L → Prop) : Prop where
  low : ∀ {a}, Low a → G a
  cross : ∀ {a b}, G a → G b → ∀ N, Low (Half.halfGamma N a b)

namespace Lowering

variable {G : L → Prop} (d : Lowering G)
  {E : Type*} [AddCommGroup E] [Module ℂ E]

def Drops (J : domain G →ₗ[ℂ] E) :=
  ∀ {a : L} (ha : Low a) (p : domain G), J (Weight.insert (d.low ha) p) = 0

theorem Drops.after {d : Lowering G} {J : domain G →ₗ[ℂ] E} (h : Drops d J)
    {a : L} (ha : G a) : Drops d (J.comp (Weight.insert ha)) := by
  intro b hb q
  rw [LinearMap.comp_apply,insert_comm]
  exact h hb _

/-- The image belongs to this domain and vanishes after the specified map. -/
def Silent (J : domain G →ₗ[ℂ] E) (p : Wave) :=
  ∃ v : domain G, v.val = p ∧ J v = 0

variable {J : domain G →ₗ[ℂ] E} {p q : Wave}

theorem Silent.add (h : Silent J p) (k : Silent J q) : Silent J (p+q) := by
  obtain ⟨x,rfl,hx⟩ := h
  obtain ⟨y,rfl,hy⟩ := k
  exact ⟨x+y,rfl,by rw [map_add,hx,hy,zero_add]⟩

theorem Silent.scale (h : Silent J p) (c : ℂ) : Silent J (c • p) := by
  obtain ⟨x,rfl,hx⟩ := h
  exact ⟨c • x,rfl,by rw [map_smul,hx,smul_zero]⟩

theorem Silent.insert {a : L} (ha : G a) (h : Silent (J.comp (Weight.insert ha)) p) :
    Silent J (mult a p) := by
  obtain ⟨x,rfl,hx⟩ := h
  exact ⟨Weight.insert ha x,rfl,hx⟩

theorem descend (T : Module.End ℂ Wave) (hs : T seed = 0)
    (hc : ∀ a, G a → ∀ (p : domain G) (J : domain G →ₗ[ℂ] E), Drops d J →
      Silent J (br T (mult a) p.val)) (p : domain G) :
    ∀ (J : domain G →ₗ[ℂ] E), Drops d J → Silent J (T p.val) := by
  refine Weight.induction (fun p => ∀ (J : domain G →ₗ[ℂ] E),
    Drops d J → Silent J (T p.val)) ?_ ?_ ?_ ?_ p
  · intro J _
    exact ⟨0,hs.symm,map_zero J⟩
  · intro x y h k J e
    rw [Submodule.coe_add,map_add]
    exact (h J e).add (k J e)
  · intro c x h J e
    rw [Submodule.coe_smul_of_tower,map_smul]
    exact (h J e).scale c
  · intro a ha x h J e
    have k := (hc a ha x J e).add (Silent.insert ha (h _ (e.after ha)))
    rwa [br_apply,sub_add_cancel] at k

theorem kinetic_silent (N : R) (p : domain G) (J : domain G →ₗ[ℂ] E) (h : Drops d J) :
    Silent J (halfK N p.val) := by
  refine descend d _ (Half.halfK_seed N) ?_ p J h
  intro a ha
  apply descend d
  · rw [br_apply,mult_seed,Half.halfK_atom,Half.halfK_seed,map_zero,sub_zero]
  intro b hb q K hd
  rw [Half.halfK_double,LinearMap.smul_apply]
  apply Silent.scale
  exact ⟨Weight.insert (d.low (d.cross ha hb N)) q,rfl,hd (d.cross ha hb N) q⟩

include d in
theorem kinetic_mem (N : R) (p : domain G) : halfK N p.val ∈ domain G := by
  obtain ⟨x,e,_⟩ := kinetic_silent d N p (0 : domain G →ₗ[ℂ] ℂ) (fun {_} _ _ => rfl)
  exact e ▸ x.property

end Lowering

def lowering (u : Interaction) : Lowering (Admits u) where
  low := low u
  cross ha hb := ha.cross hb

abbrev Drops {u : Interaction} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (J : Test u →ₗ[ℂ] E) := Lowering.Drops (lowering u) J

#print axioms Lowering.kinetic_silent
#print axioms Lowering.kinetic_mem
#print axioms lowering
end ADM.Quantum.Stationary
