import SplitTotal

/-! # Polarization of symmetric functions of finite lists -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000


variable {α : Type} [AddCommMonoid α] {n k : ℕ}

/-- A symmetric family, additive separately in the letters of each list. -/
structure SymmetricAdditive (L : List α → ℂ) : Prop where
  perm : ∀ {s t}, List.Perm s t → L s = L t
  add : ∀ a b l, L ((a+b)::l) = L (a::l) + L (b::l)

namespace SymmetricAdditive

variable {L : List α → ℂ}

private theorem prepend (h : SymmetricAdditive L) (a : α) :
    SymmetricAdditive (fun l => L (a::l)) where
  perm := fun t => h.perm (t.cons a)
  add x y l := by
    rw [h.perm (List.Perm.swap (x+y) a l),h.add,h.perm (List.Perm.swap a x l),
      h.perm (List.Perm.swap a y l)]

private theorem sum_cons (h : SymmetricAdditive L) (f : Fin n → α) (S : Finset (Fin n))
    (l : List α) : L ((∑ i ∈ S, f i)::l) = ∑ i ∈ S, L (f i::l) := by
  induction S using Finset.induction_on with
  | empty =>
    have he := h.add 0 0 l
    rw [zero_add] at he
    simpa only [sum_empty] using (left_eq_add.mp he)
  | insert a S ha ih => rw [sum_insert ha,sum_insert ha,h.add,ih]

private theorem expansion (h : SymmetricAdditive L) (f : Fin n → α) (S : Finset (Fin n))
    (k : ℕ) :
    L (List.replicate k (∑ i ∈ S, f i)) =
      ∑ y : Fin k → Fin n, if ∀ i, y i ∈ S then L (List.ofFn (f ∘ y)) else 0 := by
  induction k generalizing L with
  | zero => simp
  | succ k ih =>
    have hf (g : Fin n → ℂ) : (∑ i ∈ S, g i) = ∑ i, if i ∈ S then g i else 0 := by
      rw [←sum_filter]
      simp
    rw [List.replicate_succ,h.sum_cons,hf]
    rw [←(Fin.consEquiv (fun _ : Fin (k+1) => Fin n)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fin.consEquiv_apply,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,
      List.ofFn_succ,Function.comp_apply]
    by_cases hi : i ∈ S
    · simpa only [hi,if_true,true_and,Function.comp_def] using ih (h.prepend (f i))
    simp [hi]

private theorem selection (y : Fin k → Fin k) (z : ℂ) :
    (∑ S ∈ (univ : Finset (Fin k)).powerset, (-1:ℂ)^S.card *
      (if ∀ i, y i ∈ univ \ S then z else 0)) =
      if univ \ univ.image y = ∅ then z else 0 := by
  have hx : (univ : Finset (Fin k)).powerset.filter (fun S => ∀ i, y i ∈ univ \ S) =
      (univ \ univ.image y).powerset := by
    ext S
    simp only [mem_filter,mem_powerset,subset_univ,true_and,mem_sdiff,mem_univ]
    constructor
    · intro h b hb
      refine mem_sdiff.mpr ⟨mem_univ _,fun hy => ?_⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact h i hb
    intro h i hi
    exact (mem_sdiff.mp (h hi)).2 (mem_image_of_mem y (mem_univ i))
  have ht := congrArg (Int.cast : ℤ → ℂ)
    (sum_powerset_neg_one_pow_card (x:=univ \ univ.image y))
  simp only [Int.cast_sum,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_ite,
    Int.cast_zero] at ht
  simp only [mul_ite,mul_zero,←sum_filter,hx,←sum_mul,ht,ite_mul,one_mul,zero_mul]

private theorem covers (y : Fin k → Fin k) :
    univ \ univ.image y = ∅ ↔ Function.Surjective y := by
  rw [sdiff_eq_empty_iff_subset]
  simp only [subset_iff,mem_univ,mem_image,true_and,true_implies,Function.Surjective]

/-- Polarization by inclusion and exclusion. A subset S removes those
coordinates from the diagonal argument. Only maps hitting all k labels remain. -/
theorem polarization (h : SymmetricAdditive L) (f : Fin k → α) :
    (∑ S ∈ (univ : Finset (Fin k)).powerset, (-1:ℂ)^S.card *
      L (List.replicate k (∑ i ∈ univ \ S, f i))) =
      (k.factorial:ℂ) * L (List.ofFn f) := by
  simp_rw [h.expansion f,mul_sum]
  rw [Finset.sum_comm]
  simp_rw [selection]
  rw [←sum_filter]
  trans ∑ _ : Equiv.Perm (Fin k), L (List.ofFn f)
  · symm
    refine sum_bij (fun σ _ => ⇑σ) (fun σ _ => mem_filter.mpr ⟨mem_univ _,
      (covers _).mpr σ.surjective⟩) ?_ ?_ ?_
    · intro σ _ τ _ he
      exact Equiv.ext (congrFun he)
    · intro y hy
      have hs := (covers y).mp (mem_filter.mp hy).2
      exact ⟨Equiv.ofBijective y (Finite.surjective_iff_bijective.mp hs),mem_univ _,rfl⟩
    intro σ _
    exact (h.perm (σ.ofFn_comp_perm f)).symm
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

end SymmetricAdditive

#print axioms SymmetricAdditive
#print axioms SymmetricAdditive.polarization
end ADM.Split.Moment
