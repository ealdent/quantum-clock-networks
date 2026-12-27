import Std
/- Finite intersection and the order obstruction, abstracted from the
topology. 'Patch' is meant to mean a nonempty open subset of a component.
No assertions about which configuration spaces are connected are axioms. -/
namespace Mobility
variable {X V : Type}
abbrev Region (X : Type) := X → Prop
abbrev Patches (X : Type) := Region X → Prop

def DenseOpen (P : Patches X) (A : Region X) : Prop :=
  ∀ U, P U → ∃ W, P W ∧ ∀ z, W z → U z ∧ A z

def Realizable (P : Patches X) : Prop :=
  ∀ U, P U → ∃ z, U z

theorem all_meet {P : Patches X} (existence : Realizable P)
    {A : V → Region X} (I : List V)
    (h : ∀ i ∈ I, DenseOpen P (A i)) :
    ∀ U, P U → ∃ z, U z ∧ ∀ i ∈ I, A i z := by
  induction I with
  | nil =>
    intro U hu
    obtain ⟨z,hz⟩ := existence U hu
    exact ⟨z,hz,by simp⟩
  | cons i I ih =>
    intro U hu
    obtain ⟨W,hw,sub⟩ := h i (by simp) U hu
    obtain ⟨z,hz,all⟩ := ih (fun j hj => h j (by simp [hj])) W hw
    exact ⟨z,(sub z hz).1, List.forall_mem_cons.mpr ⟨(sub z hz).2,all⟩⟩

theorem cannot_cover {P : Patches X} (ex : Realizable P)
    (I : List V) (A : V → Region X)
    (sink : ∀ z, ∃ i ∈ I, ¬ A i z)
    (h : ∀ i ∈ I, DenseOpen P (A i)) (start : ∃ U, P U) : False := by
  obtain ⟨U,hu⟩ := start
  obtain ⟨z,_,all⟩ := all_meet ex I h U hu
  obtain ⟨i,hi,no⟩ := sink z
  exact no (all i hi)

theorem pullback {Y : Type} {P : Patches X} {Q : Patches Y}
    (f : X → Y) (ex : Realizable Q) (opens : ∀ U, P U → Q (fun y => ∃ x, U x ∧ f x = y))
    (lift : ∀ U W, P U → Q W → (∃ x, U x ∧ W (f x)) →
      P (fun x => U x ∧ W (f x)))
    {A : Region Y} (h : DenseOpen Q A) : DenseOpen P (fun x => A (f x)) := by
  intro U hu
  obtain ⟨W,hw,sub⟩ := h _ (opens U hu)
  -- Using the fact that Q-patches are inhabited is required.
  obtain ⟨y,hy⟩ := ex W hw
  obtain ⟨x,hx,eq⟩ := (sub y hy).1
  have inside : W (f x) := by rw [eq]; exact hy
  exact ⟨_,lift U W hu hw ⟨x,hx,inside⟩,
    fun z hz => ⟨hz.1,(sub (f z) hz.2).2⟩⟩

theorem endpoint_bound (r s i : Nat) (_hr : 2 ≤ r) (_hs : 2 ≤ s)
    (hi : i < r+s-2) :
    i + r ≤ r+s-2 ∨ s ≤ i+1 := by omega

theorem no_opposite_endpoints {P : Patches X} (ex : Realizable P)
    (r s : Nat) (hr : 2 ≤ r) (hs : 2 ≤ s) (A : Nat → Region X)
    (sink : ∀ z, ∃ i, i < r+s-2 ∧ ¬ A i z)
    (early : ∀ i, i+r ≤ r+s-2 → DenseOpen P (A i))
    (late : ∀ i, i < r+s-2 → s ≤ i+1 → DenseOpen P (A i))
    (start : ∃ U, P U) : False := by
  apply cannot_cover ex (List.range (r+s-2)) A _ _ start
  · simpa using sink
  · intro i hi
    have h := List.mem_range.mp hi
    exact (endpoint_bound r s i hr hs h).elim (early i) (late i h)

#print axioms all_meet
#print axioms cannot_cover
#print axioms pullback
#print axioms endpoint_bound
#print axioms no_opposite_endpoints
end Mobility
