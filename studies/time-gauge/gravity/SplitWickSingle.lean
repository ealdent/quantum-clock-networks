import SplitWickProduct

/-! # When the full operator commutator equals the single contraction

The hypotheses concern the two-point function in both orientations.
Vanishing of the CCR alone on a spectator slot need not remove the
symmetric contraction on that slot.
-/
noncomputable section
namespace ADM.SplitWick.Family
variable {ι A : Type} [Ring A] [Algebra ℂ A] (F : Family ι A)
set_option maxHeartbeats 500000

def single (l m : List ι) : A :=
  slots l fun a r => slots m fun b s => (F.C a b - F.C b a) • F.W (r++s)

def Exact (l m : List ι) : Prop := F.W l * F.W m - F.W m * F.W l = F.single l m

def Apart (l m : List ι) : Prop := ∀ a ∈ l, ∀ b ∈ m, F.C a b = 0 ∧ F.C b a = 0

theorem Apart.symm {F : Family ι A} {l m : List ι} (h : F.Apart l m) : F.Apart m l :=
  fun b hb a ha => (h a ha b hb).symm

theorem single_perm {l m l' m' : List ι} (hl : l.Perm l') (hm : m.Perm m') :
    F.single l m = F.single l' m' := by
  unfold single
  apply Eq.trans (slots_perm hl _ ?_)
  · apply slots_congr
    intro a r _
    apply slots_perm hm
    intro b s t _ hp
    rw [F.W_perm (hp.append_left r)]
  · intro a r t _ hp
    apply slots_congr
    intro b s _
    rw [F.W_perm (hp.append_right s)]

theorem Exact.perm {F : Family ι A} {l m l' m' : List ι} (h : F.Exact l m)
    (hl : l.Perm l') (hm : m.Perm m') : F.Exact l' m' := by
  rw [Exact,←F.W_perm hl,←F.W_perm hm,←F.single_perm hl hm]
  exact h

private theorem slots_neg (l : List ι) (f : ι → List ι → A) :
    slots l (fun a r => -f a r) = -slots l f := by
  simpa using slots_smul l (-1:ℂ) f

theorem single_flip (l m : List ι) : F.single l m = -F.single m l := by
  unfold single
  rw [slots_comm,←slots_neg]
  apply slots_congr
  intro b s _
  rw [←slots_neg]
  apply slots_congr
  intro a r _
  rw [←neg_smul,neg_sub,F.W_perm (List.perm_append_comm (l₁:=r) (l₂:=s))]

theorem Exact.symm {F : Family ι A} {l m : List ι} (h : F.Exact l m) : F.Exact m l := by
  rw [Exact,F.single_flip,←show F.W l * F.W m - F.W m * F.W l = F.single l m from h,
    neg_sub]

theorem expand_congr (D E : ι → ι → ℂ) (l p m : List ι)
    (h : ∀ a ∈ l, ∀ b ∈ m, D a b = E a b) :
    F.expand D l p m = F.expand E l p m := by
  induction l generalizing p m with
  | nil => rfl
  | cons a l ih =>
    rw [expand,expand,ih (a::p) m (fun x hx => h x (List.mem_cons_of_mem a hx))]
    congr 1
    apply slots_congr
    intro b s hs
    rw [h a List.mem_cons_self b (cut_info hs).1]
    rw [ih p s (fun x hx y hy =>
      h x (List.mem_cons_of_mem a hx) y ((cut_info hs).2.2 y hy))]

theorem expand_free (D : ι → ι → ℂ) (l p m : List ι)
    (h : ∀ a ∈ l, ∀ b ∈ m, D a b = 0) :
    F.expand D l p m = F.W (p++(l++m)) := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    rw [expand,contract_zero _ _ _ (h a List.mem_cons_self),add_zero,
      ih (a::p) (fun x hx => h x (List.mem_cons_of_mem a hx))]
    exact F.W_perm List.perm_middle.symm

theorem product_apart (l m : List ι) (h : F.Apart l m) :
    F.W l * F.W m = F.W (l++m) := by
  rw [product,expand_free _ _ _ _ _ (fun a ha b hb => (h a ha b hb).1)]
  rfl

theorem commutes (l m : List ι) (h : ∀ a ∈ l, ∀ b ∈ m, F.C a b = F.C b a) :
    F.W l * F.W m = F.W m * F.W l := by
  rw [←sub_eq_zero,commutator,F.expand_congr F.C (flip F.C) l [] m h,sub_self]

private theorem singles_zero (l m : List ι)
    (h : ∀ a ∈ l, ∀ b ∈ m, F.C a b = F.C b a) (u : List ι → List ι → A) :
    (slots l fun a r => slots m fun b s => (F.C a b - F.C b a) • u r s) = 0 := by
  rw [←slots_zero (A:=A) l]
  apply slots_congr
  intro a r hr
  rw [←slots_zero (A:=A) m]
  apply slots_congr
  intro b s hs
  rw [h a (cut_info hr).1 b (cut_info hs).1,sub_self,zero_smul]

theorem exact_symmetric (l m : List ι) (h : ∀ a ∈ l, ∀ b ∈ m, F.C a b = F.C b a) :
    F.Exact l m := by
  rw [Exact,F.commutes l m h,sub_self,single,F.singles_zero l m h]

theorem exact_apart (l m : List ι) (h : F.Apart l m) : F.Exact l m :=
  F.exact_symmetric l m fun a ha b hb => (h a ha b hb).1.trans (h a ha b hb).2.symm

theorem expand_head (D : ι → ι → ℂ) (a : ι) (l m : List ι)
    (h : ∀ x ∈ l, ∀ y ∈ m, D x y = 0) :
    F.expand D (a::l) [] m =
      F.W (a::(l++m)) + slots m (fun b s => D a b • F.W (l++s)) := by
  rw [expand,F.expand_free D l [a] m h,contract]
  congr 1
  apply slots_congr
  intro b s hs
  rw [F.expand_free D l [] s (fun x hx y hy => h x hx y ((cut_info hs).2.2 y hy))]
  rfl

theorem exact_head (a : ι) (l m : List ι) (h : F.Apart l m) : F.Exact (a::l) m := by
  have hs : ∀ x ∈ l, ∀ y ∈ m, F.C x y = F.C y x :=
    fun x hx y hy => (h x hx y hy).1.trans (h x hx y hy).2.symm
  rw [Exact,commutator,
    F.expand_head F.C a l m (fun x hx y hy => (h x hx y hy).1),
    F.expand_head (flip F.C) a l m (fun x hx y hy => (h x hx y hy).2),
    add_sub_add_left_eq_sub,←slots_sub,single,slots_cons,
    F.singles_zero l m hs,add_zero]
  simp only [flip,sub_smul]

/-- Only the specified occurrence of a in the left word can pair
across. Its number of possible partners is unrestricted. -/
theorem exact_left (p : List ι) (a : ι) (s m : List ι) (h : F.Apart (p++s) m) :
    F.Exact (p++a::s) m :=
  (F.exact_head a (p++s) m h).perm List.perm_middle.symm (List.Perm.refl m)

theorem exact_right (l p : List ι) (a : ι) (s : List ι) (h : F.Apart l (p++s)) :
    F.Exact l (p++a::s) :=
  (F.exact_left p a s l h.symm).symm

theorem exact_left_cut {a : ι} {l r m : List ι} (hi : (a,r) ∈ cuts l) (h : F.Apart r m) :
    F.Exact l m := by
  obtain ⟨p,s,rfl,rfl⟩ := cut_iff.mp hi
  exact F.exact_left p a s m h

theorem exact_right_cut {a : ι} {l r m : List ι} (hi : (a,r) ∈ cuts m) (h : F.Apart l r) :
    F.Exact l m :=
  (F.exact_left_cut hi h.symm).symm

#print axioms Apart.symm
#print axioms single_perm
#print axioms Exact.perm
#print axioms single_flip
#print axioms Exact.symm
#print axioms expand_congr
#print axioms expand_free
#print axioms product_apart
#print axioms commutes
#print axioms exact_symmetric
#print axioms exact_apart
#print axioms expand_head
#print axioms exact_head
#print axioms exact_left
#print axioms exact_right
#print axioms exact_left_cut
#print axioms exact_right_cut
end ADM.SplitWick.Family
