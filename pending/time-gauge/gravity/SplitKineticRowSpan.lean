import SplitKineticRowBase

/-! # Wick polynomials on a prescribed set of labels -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick SplitADM
open Grid (gram)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

attribute [local irreducible] kinetic potential

variable {ι E : Type} [Ring E] [Algebra ℂ E]

/-- Finite linear combinations of Wick words in a specified set of letters. -/
def wickSpan (F : Family ι E) (p : ι → Prop) : Submodule ℂ E :=
  Submodule.span ℂ {U | ∃ l : List ι, (∀ a ∈ l, p a) ∧ F.W l = U}

variable {F : Family ι E} {p q : ι → Prop} {U V : E}

theorem word_mem (F : Family ι E) (l : List ι) (h : ∀ a ∈ l, p a) :
    F.W l ∈ wickSpan F p :=
  Submodule.subset_span ⟨l,h,rfl⟩

theorem block_mem (F : Family ι E) (P : Block ι) (h : P.On fun l => ∀ a ∈ l, p a) :
    P.wick F ∈ wickSpan F p := by
  apply Submodule.sum_mem
  intro i hi
  by_cases hc : P.c i = 0
  · rw [hc,Complex.ofReal_zero,zero_smul]
    exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (word_mem F _ (h i hi hc))

private theorem contract_mem (S : Submodule ℂ E) (d : ι → ℂ) (u : List ι → E) (l : List ι)
    (h : ∀ a r, (a,r) ∈ cuts l → u r ∈ S) : SplitWick.contract d u l ∈ S := by
  induction l generalizing u with
  | nil => exact S.zero_mem
  | cons a l ih =>
    rw [contract_cons]
    apply S.add_mem (S.smul_mem _ (h a l (by simp [cuts])))
    exact ih _ fun b r hr => h b (a::r) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(b,r),hr,rfl⟩))

private theorem expand_mem (F : Family ι E) (l r m : List ι)
    (hl : ∀ a ∈ l, p a) (hr : ∀ a ∈ r, p a) (hm : ∀ a ∈ m, p a) :
    F.expand F.C l r m ∈ wickSpan F p := by
  induction l generalizing r m with
  | nil =>
    rw [Family.expand]
    exact word_mem _ _ fun a ha => (List.mem_append.mp ha).elim (hr a) (hm a)
  | cons a l ih =>
    have ht : ∀ b ∈ l, p b := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    rw [Family.expand]
    refine Submodule.add_mem _ (ih _ _ ht ?_ hm) (contract_mem _ _ _ _ ?_)
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact hl _ List.mem_cons_self
      exact hr b h
    intro b w hw
    exact ih _ _ ht hr (fun c hc => hm _ ((cut_info hw).2.2 c hc))

/-- Cross-contractions can only delete labels already present. -/
theorem wickSpan_mul (hu : U ∈ wickSpan F p) (hv : V ∈ wickSpan F p) : U * V ∈ wickSpan F p := by
  unfold wickSpan at hu hv
  induction hu, hv using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨l,hl,rfl⟩ := hx
    obtain ⟨m,hm,rfl⟩ := hy
    rw [Family.product]
    exact expand_mem F _ _ _ hl (by simp) hm
  | zero_left => rw [zero_mul]; exact Submodule.zero_mem _
  | zero_right => rw [mul_zero]; exact Submodule.zero_mem _
  | add_left _ _ _ _ _ _ hx hy =>
    rw [add_mul]; exact Submodule.add_mem _ hx hy
  | add_right _ _ _ _ _ _ hx hy =>
    rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul_left _ _ _ _ _ h =>
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
  | smul_right _ _ _ _ _ h =>
    rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

theorem wickSpan_pow (hu : U ∈ wickSpan F p) (k : ℕ) : U ^ k ∈ wickSpan F p := by
  induction k with
  | zero =>
    rw [pow_zero,←F.W_nil]
    exact word_mem _ _ (by simp)
  | succ k ih => rw [pow_succ]; exact wickSpan_mul ih hu

/-- With no cross-contractions, the two local polynomial algebras commute.
Every functional that kills nonempty Wick words factors across them. -/
theorem wickSpan_factor (L : E →ₗ[ℂ] ℂ) (h₀ : L 1 = 1)
    (hw : ∀ a l, L (F.W (a::l)) = 0)
    (h : ∀ a b, p a → q b → F.C a b = 0 ∧ F.C b a = 0)
    (hu : U ∈ wickSpan F p) (hv : V ∈ wickSpan F q) :
    U * V = V * U ∧ L (U * V) = L U * L V := by
  unfold wickSpan at hu hv
  induction hu, hv using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨l,hl,rfl⟩ := hx
    obtain ⟨m,hm,rfl⟩ := hy
    have ha : F.Apart l m := fun a ha b hb => h a b (hl a ha) (hm b hb)
    constructor
    · rw [F.product_apart _ _ ha,F.product_apart _ _ ha.symm]
      exact F.W_perm List.perm_append_comm
    rw [F.product_apart _ _ ha]
    cases l with
    | nil => simp [h₀]
    | cons a l => simp [hw]
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ hx hy =>
    constructor
    · rw [add_mul,mul_add,hx.1,hy.1]
    rw [add_mul,map_add,map_add,hx.2,hy.2,add_mul]
  | add_right _ _ _ _ _ _ hx hy =>
    constructor
    · rw [mul_add,add_mul,hx.1,hy.1]
    rw [mul_add,map_add,map_add,hx.2,hy.2,mul_add]
  | smul_left _ _ _ _ _ h =>
    rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,h.2,smul_mul_assoc,h.1]
    exact ⟨rfl,rfl⟩
  | smul_right _ _ _ _ _ h =>
    rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,h.2,mul_smul_comm,h.1]
    exact ⟨rfl,rfl⟩

#print axioms word_mem
#print axioms block_mem
#print axioms wickSpan_mul
#print axioms wickSpan_pow
#print axioms wickSpan_factor
end ADM.Split.Moment
