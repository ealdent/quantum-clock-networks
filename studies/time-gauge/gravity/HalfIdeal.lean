import HalfSection

/-! # The exact null ideal and descent of arbitrary realizations -/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ Weight
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1120000

variable {v : Interaction} (r : Reference v)
  {E : Type*} [AddCommGroup E] [Module ℂ E]

def Drops (J : Space v →ₗ[ℂ] E) :=
  ∀ {a : L} (ha : Low a) (p : Space v), J (Weight.insert (Or.inl ha) p) = 0

theorem Drops.after {J : Space v →ₗ[ℂ] E} (h : Drops J) {a : L} (ha : Allowed v a) :
    Drops (J.comp (Weight.insert ha)) := by
  intro b hb p
  rw [LinearMap.comp_apply,insert_comm]
  exact h hb _

theorem normal_form (p : Space v) :
    ∀ (J : Space v →ₗ[ℂ] E), Drops J → J p = J (sectionMap v (reduce r p)) := by
  refine Weight.induction (fun p => ∀ (J : Space v →ₗ[ℂ] E), Drops J →
    J p = J (sectionMap v (reduce r p))) ?_ ?_ ?_ ?_ p
  · intro J _
    rw [reduce_unit,section_one]
  · intro x y hx hy J h
    rw [map_add,map_add,map_add,map_add,hx J h,hy J h]
  · intro c x hx J h
    rw [map_smul,map_smul,map_smul,map_smul,hx J h]
  · intro a ha x hx J h
    rcases ha with hl | ⟨f,e⟩
    · rw [reduce_low r hl,h hl,map_zero,map_zero]
    · have ha : Allowed v a := .inr ⟨f,e⟩
      rw [reduce_high r ha e,section_step ha e]
      exact hx _ (h.after ha)

theorem drops_iff (J : Space v →ₗ[ℂ] E) :
    Drops J ↔ LinearMap.ker (reduce r) ≤ LinearMap.ker J := by
  constructor
  · intro h p hp
    rw [LinearMap.mem_ker,normal_form r p J h,LinearMap.mem_ker.mp hp,map_zero,map_zero]
  · intro h a ha p
    exact h (LinearMap.mem_ker.mpr (reduce_low r ha p))

def lowIdeal (v : Interaction) : Submodule ℂ (Space v) :=
  ⨆ a : L, ⨆ ha : Low a, LinearMap.range (Weight.insert (Or.inl ha : Allowed v a))

theorem ideal_kernel : LinearMap.ker (reduce r) = lowIdeal v := by
  apply le_antisymm
  · intro p hp
    by_contra hn
    obtain ⟨F,hF,hI⟩ := Submodule.exists_le_ker_of_notMem
      (K := ℂ) (V := Space v) (p := lowIdeal v) (v := p) hn
    have h : Drops F := by
      intro a ha q
      exact LinearMap.mem_ker.mp (hI (Submodule.mem_iSup_of_mem a
        (Submodule.mem_iSup_of_mem ha ⟨q,rfl⟩)))
    exact hF (LinearMap.mem_ker.mp ((drops_iff r F).mp h hp))
  · refine iSup_le fun a => iSup_le fun ha => ?_
    rintro _ ⟨p,rfl⟩
    exact LinearMap.mem_ker.mpr (reduce_low r ha p)

#print axioms Drops.after
#print axioms normal_form
#print axioms drops_iff
#print axioms ideal_kernel
end ADM.Quantum.Half
