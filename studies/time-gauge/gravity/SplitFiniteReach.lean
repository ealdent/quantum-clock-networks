import SplitUnitBase
import SplitForm

/-! # Finite supports reached by a bounded number of field applications -/
noncomputable section
namespace ADM.SplitWick.FiniteCut
open ADM.Split Grid MvPolynomial Finset Filter
open Energy (Occ)
open Wave.Cube (Frequency)
open scoped Classical
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι β κ : Type} [Fintype ι] (F : Family ι (Grid.Op β κ))

/-- One layer keeps the old occupations and every occupation produced
by any one of the finitely many field operators on a basis vector. -/
def layer (S : Finset (Occ β κ)) : Finset (Occ β κ) :=
  S ∪ univ.biUnion (fun i => S.biUnion fun m => (F.φ i (basis m)).support)

def reach (S : Finset (Occ β κ)) : ℕ → Finset (Occ β κ)
  | 0 => S
  | r+1 => layer F (reach S r)

variable {v : Poly β κ} {S : Finset (Occ β κ)} {q r : ℕ}

theorem reach_mono (S : Finset (Occ β κ)) : Monotone (reach F S) := by
  apply monotone_nat_of_le_succ
  intro r
  rw [reach,layer]
  exact subset_union_left

theorem field_support (i : ι) (h : v.support ⊆ S) : (F.φ i v).support ⊆ layer F S := by
  rw [MvPolynomial.as_sum v,map_sum]
  apply MvPolynomial.support_sum.trans
  refine biUnion_subset.mpr fun m hm => ?_
  rw [Wave.monomial_basis,map_smul]
  apply MvPolynomial.support_smul.trans
  exact fun _ hp => mem_union_right _ (mem_biUnion.mpr
    ⟨i,mem_univ _,mem_biUnion.mpr ⟨m,h hm,hp⟩⟩)

omit [Fintype ι] in
private theorem contract_support (d : ι → ℂ) (l : List ι)
    (h : ∀ a t, (a,t) ∈ cuts l → (F.W t v).support ⊆ S) :
    (SplitWick.contract d F.W l v).support ⊆ S := by
  rw [SplitWick.contract,slots_index,LinearMap.sum_apply]
  apply MvPolynomial.support_sum.trans
  refine biUnion_subset.mpr fun i _ => ?_
  rw [LinearMap.smul_apply]
  exact MvPolynomial.support_smul.trans (h _ _ ((cuts l).get_mem i))

theorem word_support (hv : v.support ⊆ reach F S q) (l : List ι) (hl : l.length ≤ r) :
    (F.W l v).support ⊆ reach F S (q+r) := by
  induction r generalizing l with
  | zero =>
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    rw [he,Family.W_nil,Module.End.one_apply,Nat.add_zero]
    exact hv
  | succ r ih =>
    cases l with
    | nil =>
      rw [Family.W_nil,Module.End.one_apply]
      exact hv.trans (reach_mono F S (Nat.le_add_right _ _))
    | cons a l =>
      have ht : l.length ≤ r := Nat.le_of_succ_le_succ hl
      rw [Family.W_cons,LinearMap.sub_apply,Module.End.mul_apply]
      apply (MvPolynomial.support_sub _ _ _).trans
      apply union_subset
      · rw [←Nat.add_assoc,reach]
        exact field_support F a (ih l ht)
      apply contract_support
      intro b t he
      exact (ih t ((cut_info he).2.1.le.trans ht)).trans (reach_mono F S (by omega))

theorem block_support (hv : v.support ⊆ reach F S q) (P : Block ι) (hp : P.Degree r) :
    (P.wick F v).support ⊆ reach F S (q+r) := by
  rw [Block.wick,LinearMap.sum_apply]
  apply MvPolynomial.support_sum.trans
  refine biUnion_subset.mpr fun i hi => ?_
  rw [LinearMap.smul_apply]
  exact MvPolynomial.support_smul.trans (word_support F hv _ (hp i hi))

#print axioms reach_mono
#print axioms field_support
#print axioms word_support
#print axioms block_support
end ADM.SplitWick.FiniteCut
