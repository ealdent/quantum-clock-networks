import Formal.RingSixDigits

/-!
Split the Bell strings without moving internal links. A private bit
belongs to the laboratory of its first endpoint. The incidence
hypothesis puts its other endpoint there as well.
-/
noncomputable section
namespace RingSix
open RingGraph RingStation RingWiring RingLocal RingTensor RingGrid RingRouting
open RingBundle RingRows RingSignal RingCode RingPort

variable {E : Type} {X : Links E J}

abbrev TeamOf (m : Mode) := E → RingBundle.Active m
abbrev Home {m : Mode} (g : TeamOf (E := E) m) := fun i => (g i).val

abbrev Internal {m : Mode} (X : Links E J) (g : TeamOf (E := E) m)
    (out : Finset J) (p : RingBundle.Active m) :=
  {j : J // j ∉ out ∧ g (X j).1 = p} → Bit

def split_one (X : Links E J) (g : TeamOf (E := E) .single) (l : J) :
    Aux J ≃ Index .single × (∀ p, Internal X g {l} p) where
  toFun f := (f l, fun _ i => f i.val)
  invFun z i := if h : i = l then (z.1 : Bit)
    else z.2 (g (X i).1) ⟨i,by simpa using h,rfl⟩
  left_inv f := by funext i; by_cases h : i = l <;> simp [h]
  right_inv z := by
    apply Prod.ext
    · simp
    · funext p
      apply funext
      rintro ⟨i,h,rfl⟩
      simp only [Finset.mem_singleton] at h
      simp [h]

def split_two (X : Links E J) (g : TeamOf (E := E) .double) (l r : J) (n : l ≠ r) :
    Aux J ≃ Index .double × (∀ p, Internal X g {l,r} p) where
  toFun f := ((f l,f r), fun _ i => f i.val)
  invFun z i := if h : i = l then (z.1 : Legs).1 else
    if e : i = r then (z.1 : Legs).2 else z.2 (g (X i).1) ⟨i,by simp [h,e],rfl⟩
  left_inv f := by
    funext i
    by_cases h : i = l
    · simp [h]
    by_cases u : i = r <;> simp [h,u,n.symm]
  right_inv z := by
    apply Prod.ext
    · simp [n.symm]
    · funext p
      apply funext
      rintro ⟨i,h,rfl⟩
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
      simp [h.1,h.2]

def inside {m : Mode} (X : Links E J) (g : TeamOf (E := E) m) (out : Finset J) :=
  ∀ k, k ∉ out → g (X k).1 = g (X k).2

theorem internal_iff {m : Mode} {g : TeamOf (E := E) m} {out : Finset J} (h : inside X g out)
    (p : RingBundle.Active m) (f u : Aux J) :
    See p.val (assist X (Home g)) f u ↔
      (∀ j ∈ out, touches p.val (assist X (Home g) j) → f j = u j) ∧
      (fun j : {j : J // j ∉ out ∧ g (X j).1 = p} => f j.val) =
        (fun j => u j.val) := by
  constructor
  · intro s
    refine ⟨fun j _ => s j,funext fun j => s j.val (Or.inl ?_)⟩
    exact congrArg Subtype.val j.property.2
  rintro ⟨s,e⟩ j
  by_cases d : j ∈ out
  · exact s j d
  intro t
  have v : g (X j).1 = p := by
    rcases t with a|a
    · exact Subtype.ext a
    exact (h j d).trans (Subtype.ext a)
  exact congrFun e ⟨j,d,v⟩

theorem single_private {g : TeamOf (E := E) .single} {l : J}
    (b : joins (assist X (Home g) l) .endA .endC) (h : inside X g {l})
    (p : RingBundle.Active .single) (f u : Aux J) :
    See p.val (assist X (Home g)) f u ↔ visible p.val .endA .endC (f l) (u l) ∧
      (split_one X g l f).2 p = (split_one X g l u).2 p := by
  rw [internal_iff h]
  apply and_congr_left'
  simp only [Finset.mem_singleton,forall_eq]
  exact reversed b

theorem double_private {g : TeamOf (E := E) .double} {l r : J} (n : l ≠ r)
    (a : joins (assist X (Home g) l) .endA .hubB) (c : joins (assist X (Home g) r) .endC .hubB)
    (h : inside X g {l,r}) (p : RingBundle.Active .double) (f u : Aux J) :
    See p.val (assist X (Home g)) f u ↔
      (visible p.val .endA .hubB (f l) (u l) ∧ visible p.val .endC .hubB (f r) (u r)) ∧
      (split_two X g l r n f).2 p = (split_two X g l r n u).2 p := by
  rw [internal_iff h]
  apply and_congr_left'
  rw [Finset.forall_mem_insert]
  simp only [Finset.mem_singleton,forall_eq]
  exact and_congr (reversed a) (reversed c)

end RingSix
