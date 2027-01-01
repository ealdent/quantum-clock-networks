import HalfFockStein
import HalfFockRelations
import HalfFockFrame

/-! # Finite orthogonal Gaussian cylinders
On adjoining a unit direction, integrate along the new axis first.
The previous integral is supported on fields orthogonal to the new one.
-/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace
open scoped ComplexConjugate
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 210000

structure Cylinder where
  V : Set R
  proj : Projects V
  E : P →ₗ[ℂ] ℂ
  mass : E 1 = 1
  herm : ∀ p, E (adj p) = conj (E p)
  support : ∀ p, (∀ h ∈ V, p.val h = 0) → E p = 0
  nonneg : ∀ p, (∀ h, 0 ≤ (p.val h).re) → 0 ≤ (E p).re
  faithful : ∀ p, (∀ h, 0 ≤ (p.val h).re) → ∀ h ∈ V, 0 < (p.val h).re → 0 < (E p).re
  stein : ∀ f ∈ V, ∀ p, E (field f * p) = E (d f p)

namespace Cylinder

def zero : Cylinder where
  V := {0}
  proj f := by
    refine ⟨0,rfl,?_⟩
    rintro h rfl
    rw [B_symm,B_zero]
  E := {toFun p := p.val 0, map_add' _ _ := rfl, map_smul' _ _ := rfl}
  mass := rfl
  herm _ := rfl
  support _ hp := hp 0 rfl
  nonneg _ hp := hp _
  faithful _ _ h hh hp := by
    rw [Set.mem_singleton_iff] at hh
    subst h
    exact hp
  stein f hf p := by
    rw [Set.mem_singleton_iff] at hf
    subst f
    change B 0 0 * p.val 0 = (d 0 p).val 0
    have e := d_smul 0 0 p
    rw [zero_smul,Complex.ofReal_zero,zero_smul] at e
    rw [e,B_zero,zero_mul]
    rfl

variable (a : Cylinder) {u : R}

theorem field_orth (hu : Orth a.V u) (p : P) : a.E (field u * p) = 0 := by
  apply a.support
  intro h hh
  change B u h * p.val h = 0
  rw [B_symm,hu h hh,zero_mul]

private theorem old (hu : Orth a.V u) (f : R) (hf : f ∈ a.V) (p : P) :
    a.E (Line.average u (field f * p)) = a.E (Line.average u (d f p)) := by
  rw [Line.average_step,hu f hf,zero_smul,add_zero,a.stein f hf,Line.average_d]

private theorem fresh (hu : Orth a.V u) (he : B u u = 1) (p : P) :
    a.E (Line.average u (field u * p)) = a.E (Line.average u (d u p)) := by
  rw [Line.average_step,he,one_smul,map_add,a.field_orth hu,zero_add]

def extend (hu : Orth a.V u) (he : B u u = 1) : Cylinder where
  V := enlarge a.V u
  proj := a.proj.extend hu he
  E := a.E.comp (Line.average u)
  mass := by rw [LinearMap.comp_apply,Line.average_one,a.mass]
  herm p := by rw [LinearMap.comp_apply,Line.average_adj,a.herm,LinearMap.comp_apply]
  support p hp := by
    apply a.support
    intro h hh
    exact Line.zero_on _ _ h (fun t => hp _ ⟨h,hh,t,rfl⟩)
  nonneg p hp := a.nonneg _ (Line.nonnegative u p hp)
  faithful p hp := by
    rintro _ ⟨h,hh,t,rfl⟩ ht
    exact a.faithful _ (Line.nonnegative u p hp) h hh (Line.positive u p hp h t ht)
  stein := by
    rintro _ ⟨h,hh,t,rfl⟩ p
    rw [field_add,field_smul,add_mul,smul_mul_assoc,d_add,d_smul,
      LinearMap.comp_apply,LinearMap.comp_apply,map_add,map_add,map_smul,map_smul,
      map_add,map_add,map_smul,map_smul,a.old hu h hh,a.fresh hu he]

theorem adjoin (f : R) : ∃ b : Cylinder, a.V ⊆ b.V ∧ f ∈ b.V := by
  by_cases hf : f ∈ a.V
  · exact ⟨a,Set.Subset.rfl,hf⟩
  obtain ⟨u,hu,he,hf⟩ := a.proj.new_axis hf
  exact ⟨a.extend hu he,enlarge_subset _ _,hf⟩

theorem covers (S : Finset R) : ∃ a : Cylinder, ∀ f ∈ S, f ∈ a.V := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨zero,by simp⟩
  | @insert f S _ ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb,hf⟩ := a.adjoin f
    refine ⟨b,?_⟩
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | h
    · exact hf
    · exact hb (ha g h)

#print axioms zero
#print axioms extend
#print axioms covers
end Cylinder
end ADM.Quantum.HalfFock
