import SliceConeReflect
import SliceConeCoefficients

/-! # Separation by all characteristic speeds in one covector direction -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Cone
open Pair
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {r a b : ι → ℝ} {S T : Finset ι} {i j : ι}
  {s t M A B : ℝ}

variable [Fintype ι] [CompleteSpace E]

/-- Separate the largest speed, compress to its complement and repeat. The
induction never assumes that the effects commute. -/
theorem peel (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re) (ht : ∑ i, P i = 1)
    (hr : ∀ i, r i ≠ 0) (hb : ∀ i, b i < a i)
    (h : LocalLaw S P r a b)
    (ho : ∀ i ∈ S, ∀ j ∉ S, P i * P j = 0)
    (hi : i ∈ S) (hj : j ∈ S) (hn : P i * P j ≠ 0) :
    a i = a j ∧ (b i = b j → r i = r j) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image S a ⟨i,hi⟩
    have hv := regular_variance hmax (fun i _ => hb i) (h.regular hr (a k))
    have he (l m : ι) (hl : l ∈ S) (hm : m ∈ S) (hne : P l * P m ≠ 0) :
        reading r a b (a k) l = reading r a b (a k) m := by
      by_contra hneq
      exact hne (variance_inside ha hp ht hv hl hm hneq)
    by_cases hki : a i = a k
    · exact reading_max hki (hb j) (hr i) (he i j hi hj hn) (hb i)
    let T := S.filter fun m => reading r a b (a k) m = 0
    have hsub : T ⊆ S := Finset.filter_subset _ _
    have hlt : T ⊂ S := by
      refine ⟨hsub,fun hk' => ?_⟩
      exact reading_ne (a:=a) (b:=b) (r:=r) (i:=k) rfl (hb k) (hr k)
        (Finset.mem_filter.mp (hk' hk)).2
    have hi' : reading r a b (a k) i = 0 := reading_eq_zero hki
    have hj' := (he i j hi hj hn).symm.trans hi'
    have ho' : ∀ l ∈ T, ∀ m ∉ T, P l * P m = 0 := by
      intro l hl m hm
      have hl' := Finset.mem_filter.mp hl
      by_cases hs : m ∈ S
      · by_contra hne
        exact hm (Finset.mem_filter.mpr ⟨hs,(he l m hl'.1 hs hne).symm.trans hl'.2⟩)
      · exact ho l hl'.1 m hs
    have h' : LocalLaw T P r a b := by
      filter_upwards [h] with t ht'
      exact restrict ha ht hsub ho' ht'
    exact ih T hlt h' ho' (Finset.mem_filter.mpr ⟨hi,hi'⟩) (Finset.mem_filter.mpr ⟨hj,hj'⟩)

theorem identify (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re) (ht : ∑ i, P i = 1)
    (hr : ∀ i, r i ≠ 0) (hb : ∀ i, b i < a i)
    (h : LocalLaw Finset.univ P r a b) (hn : P i * P j ≠ 0) :
    r i = r j ∧ a i = a j ∧ b i = b j := by
  have ho : ∀ l ∈ (Finset.univ : Finset ι), ∀ m ∉ Finset.univ, P l * P m = 0 :=
    fun _ _ m hm => False.elim (hm (Finset.mem_univ m))
  have hs := peel ha hp ht hr hb h ho (Finset.mem_univ _) (Finset.mem_univ _) hn
  have hs' := peel ha hp ht hr (fun k => neg_lt_neg (hb k)) h.reflect ho
    (Finset.mem_univ _) (Finset.mem_univ _) hn
  have he : b i = b j := neg_injective hs'.1
  exact ⟨hs.2 he,hs.1,he⟩
#print axioms peel
#print axioms identify

end Cone

end ADM.Slice
