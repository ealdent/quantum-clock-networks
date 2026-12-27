import Frontiers.path_capacity.extensions.CoordinateTie

/-! Replace at least two old vertices by one point of the original
connected set, keeping the target mean. Zero weights are allowed in
this intermediate description of the smaller hull. -/
namespace PathMoments
open Set MeasureTheory Module
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι] {S : Set E}

open Finset
omit [Fintype ι] [FiniteDimensional ℝ E] in
theorem with_point {x y : E} {J : Finset ι} {f : ι → E} {w : ι → ℝ}
    {r : ℝ} (a : 0 ≤ r) (b : ∀ i, 0 ≤ w i) (c : r + ∑ i ∈ J, w i = 1)
    (d : r • y + ∑ i ∈ J, w i • f i = x) :
    x ∈ convexHull ℝ (insert y (f '' (J : Set ι))) := by
  let q : Option J → ℝ := fun o => o.elim r fun i => w i.val
  let z : Option J → E := fun o => o.elim y fun i => f i.val
  have k : ∑ i, q i = 1 := by
    rw [Fintype.sum_option,univ_eq_attach J]
    change r + ∑ i ∈ J.attach, w i.val = 1
    rwa [sum_attach]
  have h : ∑ i, q i • z i = x := by
    rw [Fintype.sum_option,univ_eq_attach J]
    change r • y + ∑ i ∈ J.attach, w i.val • f i.val = x
    rwa [sum_attach J (fun i => w i • f i)]
  rw [← h]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) k (fun i _ => ?_)
  · cases i with
    | none => exact a
    | some j => exact b j
  · apply subset_convexHull
    cases i with
    | none => exact Set.mem_insert _ _
    | some j => exact Set.mem_insert_of_mem _ ⟨j.val,j.property,rfl⟩

theorem smaller [Nontrivial ι] (b : AffineBasis ι ℝ E) (a : ∀ i, b i ∈ S)
    (h : IsPreconnected S) {p : ι → ℝ} (u : ∀ i, 0 < p i) (s : ∑ i, p i = 1) :
    ∃ F : Finset E, ↑F ⊆ S ∧ F.card < Fintype.card ι ∧
      (∑ i, p i • b i) ∈ convexHull ℝ (F : Set E) := by
  classical
  obtain ⟨y,hy,B,v,k,i,j,e,ri,rj⟩ := equal_max b a h u
  let r := B⁻¹
  let w := fun t => p t - r * b.coord t y
  have pos (t) : 0 ≤ w t := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (k t)
    (inv_pos.mpr v).le).trans_eq (inv_mul_cancel_left₀ v.ne' _))
  let J := (Finset.univ.erase i).erase j
  have skip (t) (m : t ∉ J) : w t = 0 := by
    by_cases c : t = i
    · rw [c];simp only [w,ri,r,inv_mul_cancel_left₀ v.ne',sub_self]
    have q : t = j := by
      by_contra l
      exact m (mem_erase.mpr ⟨l,mem_erase.mpr ⟨c,mem_univ _⟩⟩)
    rw [q];simp only [w,rj,r,inv_mul_cancel_left₀ v.ne',sub_self]
  refine ⟨insert y (J.image b),?_,?_,?_⟩
  · simp only [coe_insert,coe_image]
    exact Set.insert_subset hy (Set.image_subset_iff.mpr fun t _ => a t)
  · have jmem := mem_erase.mpr ⟨e.symm,mem_univ j⟩
    have l : J.card + 1 < Fintype.card ι := by
      have t := (erase_ssubset jmem)
      have r := Finset.card_lt_card t
      rw [card_erase_of_mem (mem_univ i),card_univ] at r
      unfold J
      omega
    exact lt_of_le_of_lt ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)) l
  · rw [coe_insert,coe_image]
    apply with_point (r:=r) (inv_pos.mpr v).le pos
    · rw [sum_subset (subset_univ _) (fun t _ m => skip t m)]
      simp only [w,sum_sub_distrib,← mul_sum,b.sum_coord_apply_eq_one,s,mul_one]
      ring
    · rw [sum_subset (subset_univ _) (fun t _ m => by rw [skip t m,zero_smul])]
      simp only [w,sub_smul,mul_smul,sum_sub_distrib,← Finset.smul_sum,
        b.linear_combination_coord_eq_self,add_sub_cancel]

end
end PathMoments
