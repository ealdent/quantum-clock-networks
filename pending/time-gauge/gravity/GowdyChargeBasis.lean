import GowdyVolumeUVSumBase
import GowdyProductSlot

/-! # Occupation basis of the radial radiation space

A finite occupation string is a word of oscillator number kets.
Testing the adjoint of a one-slot map on all number coordinates
successively frees the finitely many non-vacuum slots of any word. -/

noncomputable section
namespace ADM.Gowdy.VolumeUV.Charged
open Product (Word level after_level fill slot)
open scoped InnerProductSpace
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

def number_word (j : ℕ →₀ ℕ) : Word ground :=
  ⟨fun n => ket (j n), by
    obtain ⟨N,hN⟩ := Finset.exists_nat_subset_range j.support
    refine ⟨N, fun n hn => ?_⟩
    have hz : j n = 0 := Finsupp.notMem_support_iff.mp
      (fun h => not_lt.mpr hn (Finset.mem_range.mp (hN h)))
    exact congrArg ket hz⟩

theorem number_word_apply (j : ℕ →₀ ℕ) (n : ℕ) :
    (number_word j).val n = ket (j n) := rfl

def number (j : ℕ →₀ ℕ) : Radiation := Product.ket (number_word j)

theorem number_zero : number 0 = Ω :=
  congrArg Product.ket (Subtype.ext (funext fun _ => rfl) :
    number_word 0 = Product.reference ground)

theorem number_orthonormal : Orthonormal ℂ number := by
  classical
  rw [orthonormal_iff_ite]
  intro j l
  by_cases h : j = l
  · subst l
    rw [if_pos rfl, number, Product.inner_ket _ _ (after_level (number_word j))
      (after_level (number_word j))]
    refine Finset.prod_eq_one fun i _ => ?_
    exact (coordinate_apply (j i) (ket (j i))).trans (by rw [ket_apply, if_pos rfl])
  rw [if_neg h]
  obtain ⟨i,hi⟩ : ∃ i, j i ≠ l i := by
    by_contra! hh
    exact h (Finsupp.ext hh)
  have ho : ⟪ket (j i),ket (l i)⟫_ℂ = 0 :=
    (coordinate_apply (j i) (ket (l i))).trans (by rw [ket_apply, if_neg hi])
  have he := Product.inner_fill (number_word j) (number_word l) i
    ((number_word j).val i) ((number_word l).val i)
  rw [Product.fill_self, Product.fill_self, number_word_apply, number_word_apply,
    ho, mul_zero] at he
  exact he

theorem number_ext {x y : Radiation}
    (h : ∀ j : ℕ →₀ ℕ, ⟪number j,x⟫_ℂ = ⟪number j,y⟫_ℂ) : x = y := by
  have aux (n : ℕ) (f : Word ground) (ht : ∀ i ≥ n, ∃ m, f.val i = ket m) :
      ⟪Product.ket f,x⟫_ℂ = ⟪Product.ket f,y⟫_ℂ := by
    induction n generalizing f with
    | zero =>
      choose m hm using fun i => ht i (Nat.zero_le i)
      let j : ℕ →₀ ℕ := Finsupp.onFinset (Finset.range (level f))
        (fun i => if i < level f then m i else 0) (by
          intro i hi
          exact Finset.mem_range.mpr (by by_contra e; simp [e] at hi))
      have he : f = number_word j := by
        apply Subtype.ext
        funext i
        change f.val i = ket (if i < level f then m i else 0)
        split_ifs with hi
        · exact hm i
        · exact after_level f i (le_of_not_gt hi)
      rw [he]
      exact h j
    | succ n ih =>
      have he : ContinuousLinearMap.adjoint (slot f n) x =
          ContinuousLinearMap.adjoint (slot f n) y := by
        ext m
        rw [← coordinate_apply m, ← coordinate_apply m]
        change ⟪ket m, ContinuousLinearMap.adjoint (slot f n) x⟫_ℂ =
          ⟪ket m, ContinuousLinearMap.adjoint (slot f n) y⟫_ℂ
        rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
          Product.slot_apply]
        apply ih
        intro i hi
        rcases hi.eq_or_lt with hi | hi
        · subst i
          exact ⟨m, by simp [fill]⟩
        · simpa only [fill, if_neg hi.ne'] using ht i hi
      rw [← Product.slot_self f n, ← ContinuousLinearMap.adjoint_inner_right, he,
        ContinuousLinearMap.adjoint_inner_right]
  exact Product.ext_ket fun f => aux (level f) f fun i hi => ⟨0, after_level f i hi⟩

theorem number_total : (Submodule.span ℂ (Set.range number))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  apply number_ext
  intro j
  rw [inner_zero_right]
  exact (Submodule.mem_orthogonal _ _).mp hx (number j) (Submodule.subset_span ⟨j,rfl⟩)

def number_basis : HilbertBasis (ℕ →₀ ℕ) ℂ Radiation :=
  HilbertBasis.mkOfOrthogonalEqBot number_orthonormal number_total

theorem number_basis_apply (j : ℕ →₀ ℕ) : number_basis j = number j :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot number_orthonormal number_total) j

#print axioms number_word
#print axioms number_word_apply
#print axioms number
#print axioms number_zero
#print axioms number_orthonormal
#print axioms number_ext
#print axioms number_total
#print axioms number_basis
#print axioms number_basis_apply

end ADM.Gowdy.VolumeUV.Charged
