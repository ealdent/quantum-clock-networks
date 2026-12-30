import ModularTime.IntrinsicAxis

namespace ModularTime.Epoch
open Set
noncomputable section

open Filter Topology Function Equiv
variable {L X : Type*} [TopologicalSpace L] [MetricSpace X]
  {π : L → X} {G : Subgroup (Perm L)} {a b : Perm L}

variable [ConditionallyCompleteLinearOrder L] [OrderTopology L] [DenselyOrdered L]
  (c : Cover π G)
include c

/-- Conditional sufficiency of an unordered collection of isometries.
No real-time group action is assumed on the ordered cover. -/
theorem Cover.axis [Nontrivial X] (o : L) :
    ∃ e : ℝ ≃o L, e 0 = o ∧ Ruler.Dial (π ∘ e) ∧ Surjective (π ∘ e) ∧
    (∀ t, ∃ a ∈ G, ∀ s, a (e s) = e (t+s)) ∧
    ∀ a : Perm L, (∃ b ∈ G, b*b = a) ↔ ∃ t, ∀ s, a (e s) = e (t+s) := by
  haveI : Nontrivial L := c.covers.nontrivial
  obtain ⟨e,k,m⟩ := c.coordinate o
  have live : ∃ x, (π ∘ e) x ≠ (π ∘ e) 0 := by
    obtain ⟨y,h⟩ := exists_ne ((π ∘ e) 0)
    obtain ⟨x,r⟩ := c.covers.comp e.surjective y
    exact ⟨x,r ▸ h⟩
  refine ⟨e,k,⟨c.cont.comp e.continuous,?_,live⟩,c.covers.comp e.surjective,?_,?_⟩
  · intro t s r
    obtain ⟨u,l,_,g⟩ := m r
    simp only [Function.comp_apply,add_comm t r,add_comm s r,← g,c.preserve u l]
  · intros t
    obtain ⟨a,u,_,h⟩ := m t
    exact ⟨a,u,h⟩
  intro a
  constructor
  · rintro ⟨b,v,rfl⟩
    have s : StrictMono (b*b : Perm L) := by
      rcases (c.motion b v).strictMono_of_inj b.injective with p|p
      · exact p.comp p
      exact p.comp p
    let t := e.symm ((b*b) o)
    obtain ⟨a,u,r,h⟩ := m t
    have z : a o = (b*b) o := by
      simpa only [k,add_zero,t,OrderIso.apply_symm_apply] using h 0
    exact ⟨t,(c.unique u (G.mul_mem v v) r s z) ▸ h⟩
  rintro ⟨t,h⟩
  obtain ⟨b,v,_,g⟩ := m (t/2)
  refine ⟨b,v,?_⟩
  ext x
  obtain ⟨s,rfl⟩ := e.surjective x
  rw [Perm.mul_apply,g,g,← add_assoc,add_halves,h]
end
end ModularTime.Epoch
