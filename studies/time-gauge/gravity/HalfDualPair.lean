import HalfDualPanel
import HalfDualWords

/-!
# Orthogonality from spatial symmetry

Two independent lists of smearing variables cover the bra and ket.
The two realizations may differ. The only imposed symmetry is on the
test domain, even though linear extensions simplify bookkeeping.
-/
noncomputable section
namespace ADM.Quantum.Half.Dual
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 235000
set_option maxHeartbeats 1300000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {G : L → Prop} {I J : Finset ℕ}

def Balanced (G : L → Prop) (A B : Wave →ₗ[ℂ] E) : Prop :=
  ∀ u p q, p ∈ domain G → q ∈ domain G →
    ⟪A (deriv u p),B q⟫_ℂ + ⟪A p,B (deriv u q)⟫_ℂ = 0

variable {A B : Wave →ₗ[ℂ] E}

private theorem separated (h : Disjoint I J) {i : ℕ} (hi : i ∈ I) : i ∉ J :=
  fun hj => Finset.disjoint_left.mp h hi hj

private def pairPanel (h : Balanced G A B) (hij : Disjoint I J) : Panel G (I ∪ J) where
  obs a b := ⟪A (mult a (word I b)),B (word J b)⟫_ℂ
  first a c b := by
    rw [mult_diff,map_sub,inner_sub_left]
  scale r a b := by
    rw [mult_real,map_smul,inner_smul_left,Complex.conj_ofReal]
  side i hi a c d b := by
    rcases Finset.mem_union.mp hi with hi | hj
    · have hn := separated hij hi
      rw [word_set hi,word_set hi,word_set hi,word_skip hn,word_skip hn,word_skip hn,
        mult_diff,map_sub,map_sub,inner_sub_left]
    · have hn := separated hij.symm hj
      rw [word_set hj,word_set hj,word_set hj,word_skip hn,word_skip hn,word_skip hn,
        mult_diff,map_sub,inner_sub_right]
  balance u a b ha hb := by
    have hp : mult a (word I b) ∈ domain G := by
      rw [← waveMul_atom]
      exact waveMul_mem ha.atom_mem (word_mem b hb)
    have e := h u _ _ hp (word_mem (I:=J) b hb)
    rw [deriv_mult,deriv_word,deriv_word,map_sum,map_add,map_sum,map_sum,
      inner_add_left,sum_inner,inner_sum,add_assoc] at e
    rw [Finset.sum_union hij]
    refine Eq.trans ?_ e
    congr 2
    · apply Finset.sum_congr rfl
      intro i hi
      rw [word_skip (separated hij hi)]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [word_skip (separated hij.symm hi)]

theorem Balanced.words (h : Balanced G A B) (s : Stable G)
    (hij : Disjoint I J) {a : L} (ha : Low a) {b : ℕ → L} (hb : ∀ i, Movable G (b i)) :
    ⟪A (mult a (word I b)),B (word J b)⟫_ℂ = 0 := by
  obtain ⟨d,r,p,e,v⟩ := ha.pure
  rw [mult_congr v]
  exact (pairPanel h hij).vanish s (a:=d) ⟨r,p,e⟩ hb

private theorem fresh_index (I J : Finset ℕ) : ∃ i : ℕ, i ∉ I ∧ i ∉ J := by
  let n := (I ∪ J).sup id
  have hn : n+1 ∉ I ∪ J := by
    intro h
    have e : n+1 ≤ n := Finset.le_sup (f:=id) h
    omega
  exact ⟨n+1,fun hi => hn (Finset.mem_union_left _ hi),fun hj => hn (Finset.mem_union_right _ hj)⟩

theorem word_induction (s : Stable G) (J : Finset ℕ) (P : Wave → Prop)
    (ha : ∀ p q, P p → P q → P (p+q))
    (hc : ∀ (c : ℂ) p, P p → P (c • p))
    (hw : ∀ (I : Finset ℕ) (b : ℕ → L), Disjoint I J → (∀ i, Movable G (b i)) → P (word I b))
    (p : domain G) : P p.val := by
  have aux (q : domain G) : ∀ (I : Finset ℕ) (b : ℕ → L), Disjoint I J →
      (∀ i, Movable G (b i)) → P (waveMul (word I b) q.val) := by
    induction q using Weight.induction with
    | hs =>
      intro I b h e
      change P (waveMul _ seed)
      rw [waveMul_seed]
      exact hw I b h e
    | ha p q ih ik =>
      intro I b h e
      change P (waveMul _ (p.val + q.val))
      rw [show waveMul (word I b) (p.val+q.val) =
        waveMul (word I b) p.val + waveMul (word I b) q.val by
          apply Subtype.ext
          funext z
          exact mul_add _ _ _]
      exact ha _ _ (ih I b h e) (ik I b h e)
    | hc c p ih =>
      intro I b h e
      change P (waveMul _ (c • p.val))
      rw [show waveMul (word I b) (c • p.val) = c • waveMul (word I b) p.val by
        apply Subtype.ext
        funext z
        exact mul_left_comm _ _ _]
      exact hc c _ (ih I b h e)
    | hm a h p ih =>
      intro I b hd hb
      obtain ⟨j,hj,hj'⟩ := fresh_index I J
      obtain ⟨c,k,r⟩ := s.rep h
      have e : ∀ i, Movable G (Function.update b j c i) := by
        intro i
        by_cases he : i = j
        · subst i; rwa [Function.update_self]
        · rw [Function.update_of_ne he]; exact hb i
      have ev := ih (insert j I) (Function.update b j c)
          (Finset.disjoint_insert_left.mpr ⟨hj',hd⟩) e
      rw [word_insert hj,Function.update_self,word_skip hj] at ev
      rw [Weight.insert_val,mult_congr r]
      suffices waveMul (word I b) (mult c p.val) = waveMul (mult c (word I b)) p.val by
        rwa [this]
      apply Subtype.ext
      funext z
      rw [waveMul_apply,waveMul_apply,mult_apply,mult_apply]
      ring
  have h : Movable G 0 := by
    intro x
    rw [smear,mul_zero,atom_zero]
    exact (domain G).zero_mem
  have e := aux p ∅ (fun _ => 0) (Finset.disjoint_empty_left _) (fun _ => h)
  rwa [word_empty,waveMul_comm,waveMul_seed] at e

theorem Balanced.orthogonal (h : Balanced G A B) (s : Stable G)
    {a : L} (ha : Low a) (p q : domain G) :
    ⟪A (mult a p.val),B q.val⟫_ℂ = 0 := by
  apply word_induction s ∅ (fun w => ⟪A (mult a w),B q.val⟫_ℂ = 0) _ _ _ p
  · intro v w hv hw
    rw [map_add,map_add,inner_add_left,hv,hw,zero_add]
  · intro c v hv
    rw [map_smul,map_smul,inner_smul_left,hv,mul_zero]
  · intro I b _ hb
    apply word_induction s I (fun w => ⟪A (mult a (word I b)),B w⟫_ℂ = 0) _ _ _ q
    · intro v w hv hw
      rw [map_add,inner_add_right,hv,hw,zero_add]
    · intro c v hv
      rw [map_smul,inner_smul_right,hv,mul_zero]
    · intro J c hd hc
      let d := fun i => if i ∈ I then b i else c i
      have hm : ∀ i, Movable G (d i) := by
        intro i
        unfold d
        split
        · exact hb i
        · exact hc i
      have e := h.words s hd.symm ha hm
      have hi : word I d = word I b := word_congr (fun _ he => if_pos he)
      have hj : word J d = word J c := word_congr (fun _ he => if_neg (separated hd he))
      rwa [hi,hj] at e

#print axioms Balanced.words
#print axioms word_induction
#print axioms Balanced.orthogonal
end ADM.Quantum.Half.Dual
