import Std
/-!
In a basis common to a family of control energies, distinct selected rays
annihilated by the same fixed interaction must have incomparable supports.
The final theorem bounds any family of distinct rays using a supplied finite
enumeration of support masks. No spectral theorem is assumed inside this file.
-/
namespace Commuting
variable {I T R : Type} [Mul R] [Zero R]

def On (w : I → R) (i : I) := w i ≠ 0

def Select (K : (I → R) → Prop) (D : I → R) (e : R) (w : I → R) : Prop :=
  K w ∧ (∀ i, On w i → D i = e) ∧
    ∀ z, K z → (∀ i, D i * z i = e * z i) → ∃ c : R, ∀ i, z i = c * w i

theorem nested {K : (I → R) → Prop} {D : I → R} {w z : I → R} {e : R}
    (zero : ∀ a : R, a * 0 = 0) (sel : Select K D e w)
    (valid : K z) (sub : ∀ i, On z i → On w i) : ∃ c : R, ∀ i, z i = c * w i := by
  apply sel.2.2 z valid
  intro i
  by_cases h : z i = 0
  · rw [h,zero,zero]
  · rw [sel.2.1 i (sub i h)]

theorem incomparable {K : (I → R) → Prop} {D : T → I → R} {w : T → I → R} {e : T → R}
    (zero : ∀ a : R, a * 0 = 0) (sel : ∀ t, Select K (D t) (e t) (w t))
    (sep : ∀ s t, (∃ c : R, ∀ i, w s i = c * w t i) → s=t)
    (s t : T) (sub : ∀ i, On (w s) i → On (w t) i) : s=t :=
  sep s t (nested zero (sel t) (sel s).1 sub)

theorem distinct_count {A B : Type} (f : A → B) (u : List A) (m : List B) (nd : u.Nodup)
    (incl : u.map f ⊆ m) (inj : ∀ a b, f a = f b → a=b) : u.length ≤ m.length := by
  have nodup : (u.map f).Nodup := by
    induction u generalizing m with
    | nil => simp
    | cons a l ih =>
      simp only [List.nodup_cons] at nd
      apply List.nodup_cons.mpr
      constructor
      · intro h
        obtain ⟨b,hb,he⟩ := List.mem_map.mp h
        exact nd.1 ((inj b a he) ▸ hb)
      · exact ih (m:=l.map f) nd.2 (fun _ k => k)
  have le : ∀ (s : List B), s.Nodup → s ⊆ m → s.length ≤ m.length := by
    classical
    clear incl
    intro s
    induction s generalizing m with
    | nil => simp
    | cons a l ih =>
      intro ns sub
      obtain ⟨h,tail⟩ := List.nodup_cons.mp ns
      have keep : l ⊆ m.erase a := by
        intro x hx
        have n : x ≠ a := by intro e; exact h (e ▸ hx)
        exact (List.mem_erase_of_ne n).mpr (sub (List.mem_cons_of_mem a hx))
      have y := ih (m:=m.erase a) tail keep
      have p := List.length_erase_of_mem (sub (List.mem_cons_self (a:=a) (l:=l)))
      have hm : m ≠ [] := by
        have e : a ∈ m := sub (by simp)
        intro hf
        simp [hf] at e
      cases m with
      | nil => contradiction
      | cons b t => simp only [List.length_cons] at *; omega
  simpa using le (u.map f) nodup incl

theorem finite_test {K : (I → R) → Prop} {D : T → I → R} {w : T → I → R} {e : T → R}
    (zero : ∀ a : R, a * 0 = 0) (sel : ∀ t, Select K (D t) (e t) (w t))
    (sep : ∀ s t, (∃ c : R, ∀ i, w s i = c * w t i) → s=t)
    (tests : List T) (nd : tests.Nodup)
    (masks : List (I → Prop)) (all : ∀ t, On (w t) ∈ masks) :
    tests.length ≤ masks.length := by
  refine distinct_count (fun t => On (w t)) tests masks nd ?_ ?_
  · intro x h
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    exact all t
  · intro a b eq
    exact incomparable zero sel sep a b (fun i h => (congrFun eq i).mp h)
#print axioms nested
#print axioms incomparable
#print axioms distinct_count
#print axioms finite_test
end Commuting
