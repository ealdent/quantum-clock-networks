import Std

/-!
A finite collection of vertices each chooses a neighbor or a loose leg.
A listing puts each vertex before its chosen neighbor. Paths to loose
legs are inductive, so the definition requires finite termination.
Finiteness is witnessed by a list covering the vertex type.
-/
namespace LooseForest
variable {V : Type} {f : V → Option V} {w : List V} {v : V}

inductive Reaches (f : V → Option V) : V → Prop where
  | loose {x} : f x = none → Reaches f x
  | follow {x y} : f x = some y → Reaches f y → Reaches f x

def Respects (f : V → Option V) : List V → Prop
  | [] => True
  | x :: t => (∀ y, f x = some y → y ∈ t) ∧ Respects f t

def Listing (f : V → Option V) (w : List V) :=
  w.Nodup ∧ (∀ x, x ∈ w) ∧ Respects f w

theorem terminates (valid : Respects f w) (mem : v ∈ w) : Reaches f v := by
  induction w generalizing v with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons x t ih =>
    rw [Respects] at valid
    rcases List.mem_cons.mp mem with rfl | later
    · cases h : f v with
      | none => exact .loose h
      | some y => exact .follow h (ih valid.2 (valid.1 y h))
    · exact ih valid.2 later

/-- Place x at the front if it is missing and its target is already present. -/
theorem insert_vertex (nd : w.Nodup) (valid : Respects f w)
    (ready : ∀ y, f v = some y → y ∈ w) :
    ∃ t, t.Nodup ∧ Respects f t ∧ v ∈ t ∧ w ⊆ t := by
  by_cases mem : v ∈ w
  · exact ⟨w,nd,valid,mem,List.Subset.refl _⟩
  · exact ⟨v::w,List.nodup_cons.mpr ⟨mem,nd⟩,
      by rw [Respects]; exact ⟨ready,valid⟩,by simp,List.subset_cons_of_subset v (List.Subset.refl _)⟩

/-- Extend an existing partial listing along any terminating path. -/
theorem insert_path (path : Reaches f v) (nd : w.Nodup) (valid : Respects f w) :
    ∃ t, t.Nodup ∧ Respects f t ∧ v ∈ t ∧ w ⊆ t := by
  induction path with
  | loose h =>
    exact insert_vertex nd valid (by simp [h])
  | follow h _ ih =>
    obtain ⟨u,un,ok,mem,sub⟩ := ih
    obtain ⟨t,tn,good,hv,sub'⟩ := insert_vertex un ok
      (fun y e => (Option.some.inj (e.symm.trans h)).symm ▸ mem)
    exact ⟨t,tn,good,hv,sub.trans sub'⟩

theorem cover_paths (ends : ∀ x, Reaches f x) (vertices : List V) :
    ∃ t, t.Nodup ∧ Respects f t ∧ vertices ⊆ t := by
  induction vertices with
  | nil => exact ⟨[],by simp,trivial,List.Subset.refl _⟩
  | cons x tail ih =>
    obtain ⟨w,nd,valid,covered⟩ := ih
    obtain ⟨t,tn,ok,mem,sub⟩ := insert_path (ends x) nd valid
    exact ⟨t,tn,ok,List.cons_subset.mpr ⟨mem,covered.trans sub⟩⟩

theorem listing_iff (vertices : List V) (finite : ∀ x, x ∈ vertices) :
    (∃ w, Listing f w) ↔ ∀ x, Reaches f x := by
  constructor
  · rintro ⟨w,_,all,ok⟩ x
    exact terminates ok (all x)
  · intro ends
    obtain ⟨t,tn,ok,covered⟩ := cover_paths ends vertices
    exact ⟨t,tn,fun x => covered (finite x),ok⟩

theorem has_loose (path : Reaches f v) : ∃ y, f y = none := by
  induction path with
  | loose eq => exact ⟨_,eq⟩
  | follow _ _ ih => exact ih

theorem no_loose (x : V) (closed : ∀ y, f y ≠ none) : ¬ ∃ w, Listing f w := by
  rintro ⟨w,_,all,ok⟩
  obtain ⟨y,h⟩ := has_loose (terminates ok (all x))
  exact closed y h

#print axioms terminates
#print axioms insert_vertex
#print axioms insert_path
#print axioms cover_paths
#print axioms listing_iff
#print axioms has_loose
#print axioms no_loose
end LooseForest
