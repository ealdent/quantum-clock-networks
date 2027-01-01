import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Complex.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! # Sums over single slots in a word

There is one cut for each occurrence, including equal occurrences. No equality
test on the alphabet or division by a symmetry factor is required.
-/
noncomputable section
namespace ADM.SplitWick
variable {ι A : Type}

def cuts : List ι → List (ι × List ι)
  | [] => []
  | a :: l => (a,l) :: (cuts l).map (fun z => (z.1,a :: z.2))

theorem cut_iff {l r : List ι} {a : ι} :
    (a,r) ∈ cuts l ↔ ∃ p s, l = p ++ a :: s ∧ r = p ++ s := by
  induction l generalizing r with
  | nil =>
    constructor
    · simp [cuts]
    · rintro ⟨p,s,h,_⟩
      cases p <;> simp at h
  | cons x l ih =>
    constructor
    · intro h
      rcases List.mem_cons.mp h with h | h
      · cases h
        exact ⟨[],_,rfl,rfl⟩
      · obtain ⟨⟨b,u⟩,hu,he⟩ := List.mem_map.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl,rfl⟩ := he
        obtain ⟨p,s,rfl,rfl⟩ := ih.mp hu
        exact ⟨x::p,s,rfl,rfl⟩
    · rintro ⟨p,s,h,rfl⟩
      cases p with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact List.mem_cons_self
      | cons y p =>
        simp only [List.cons_append,List.cons.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨(a,p++s),ih.mpr ⟨p,s,rfl,rfl⟩,rfl⟩)

theorem cut_info {l r : List ι} {a : ι} (h : (a,r) ∈ cuts l) :
    a ∈ l ∧ r.length < l.length ∧ ∀ x ∈ r, x ∈ l := by
  obtain ⟨p,s,rfl,rfl⟩ := cut_iff.mp h
  refine ⟨by simp,by simp,?_⟩
  intro x hx
  simp only [List.mem_append,List.mem_cons] at hx ⊢
  exact hx.imp_right Or.inr

section Sums
variable [AddCommGroup A]

def slots (l : List ι) (f : ι → List ι → A) : A :=
  ((cuts l).map (fun z => f z.1 z.2)).sum

@[simp] theorem slots_nil (f : ι → List ι → A) : slots [] f = 0 := rfl

@[simp] theorem slots_cons (a : ι) (l : List ι) (f : ι → List ι → A) :
    slots (a::l) f = f a l + slots l (fun b r => f b (a::r)) := by
  simp only [slots,cuts,List.map_cons,List.map_map,List.sum_cons,Function.comp_def]

theorem slots_congr (l : List ι) {f g : ι → List ι → A}
    (h : ∀ a r, (a,r) ∈ cuts l → f a r = g a r) : slots l f = slots l g := by
  apply congrArg List.sum
  exact List.map_congr_left (fun z hz => h z.1 z.2 hz)

theorem slots_append (l m : List ι) (f : ι → List ι → A) :
    slots (l++m) f = slots l (fun a r => f a (r++m)) +
      slots m (fun b s => f b (l++s)) := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    rw [List.cons_append,slots_cons,ih,slots_cons,add_assoc]
    rfl

@[simp] theorem slots_zero (l : List ι) : slots l (fun _ _ => (0:A)) = 0 := by
  induction l <;> simp_all

theorem slots_add (l : List ι) (f g : ι → List ι → A) :
    slots l (fun a r => f a r + g a r) = slots l f + slots l g := by
  induction l generalizing f g with
  | nil => simp
  | cons x l ih =>
    rw [slots_cons,ih,slots_cons,slots_cons]
    abel

theorem slots_sub (l : List ι) (f g : ι → List ι → A) :
    slots l (fun a r => f a r - g a r) = slots l f - slots l g := by
  induction l generalizing f g with
  | nil => simp
  | cons x l ih =>
    rw [slots_cons,ih,slots_cons,slots_cons]
    abel

theorem slots_comm (l m : List ι) (f : ι → List ι → ι → List ι → A) :
    slots l (fun a r => slots m (f a r)) =
      slots m (fun b s => slots l (fun a r => f a r b s)) := by
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    rw [slots_cons,ih]
    simp only [slots_cons,slots_add]

theorem slots_perm {l m : List ι} (h : l.Perm m) (f : ι → List ι → A)
    (hf : ∀ a r s, r.length < l.length → r.Perm s → f a r = f a s) :
    slots l f = slots m f := by
  induction h generalizing f with
  | nil => rfl
  | cons a h ih =>
    rw [slots_cons,slots_cons,hf a _ _ (by simp) h]
    exact congrArg _ (ih _ fun b r s hr hp => hf b _ _ (by simpa using hr) (hp.cons a))
  | swap a b l =>
    rw [slots_cons,slots_cons,slots_cons,slots_cons]
    have he : slots l (fun c r => f c (b::a::r)) =
        slots l (fun c r => f c (a::b::r)) := by
      apply slots_congr
      intro c r hr
      apply hf
      · simpa using (cut_info hr).2.1
      exact List.Perm.swap _ _ _
    rw [he]
    abel
  | trans h k ih ik =>
    exact (ih _ hf).trans (ik _ fun a r s hr hp =>
      hf a _ _ (by rw [h.length_eq]; exact hr) hp)

end Sums
section Algebra
variable [Ring A] [Algebra ℂ A]

theorem slots_smul (l : List ι) (d : ℂ) (f : ι → List ι → A) :
    slots l (fun a r => d • f a r) = d • slots l f := by
  induction l generalizing f with
  | nil => simp
  | cons x l ih => rw [slots_cons,ih,slots_cons,smul_add]

omit [Algebra ℂ A] in
theorem slots_mul_left (l : List ι) (x : A) (f : ι → List ι → A) :
    slots l (fun a r => x * f a r) = x * slots l f := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih => rw [slots_cons,ih,slots_cons,mul_add]

omit [Algebra ℂ A] in
theorem slots_mul_right (l : List ι) (x : A) (f : ι → List ι → A) :
    slots l (fun a r => f a r * x) = slots l f * x := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih => rw [slots_cons,ih,slots_cons,add_mul]

end Algebra

#print axioms cut_iff
#print axioms cut_info
#print axioms slots_nil
#print axioms slots_cons
#print axioms slots_congr
#print axioms slots_append
#print axioms slots_zero
#print axioms slots_add
#print axioms slots_sub
#print axioms slots_comm
#print axioms slots_perm
#print axioms slots_smul
#print axioms slots_mul_left
#print axioms slots_mul_right
end ADM.SplitWick
