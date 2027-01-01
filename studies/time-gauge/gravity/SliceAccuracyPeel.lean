import SliceAccuracySeparated
import SliceConeReflect

/-! # Uniform estimates from both characteristic directions -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Accuracy
open Pair Cone
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {i j : ι} {S T : Finset ι} {r a b : ι → ℝ}
  {z : Jet} {F : ι → Frame} {i₀ : ι} {h : ℝ}
variable {R : Set (Row ι)} {k n : ℕ} {x : Row ι}

/-- Compress away the first characteristic sector. Along any chain that
can still separate two outcomes there are at most n−1 steps. -/
theorem peel (hr : ∀ i, r i ≠ 0) (hb : ∀ i, b i < a i)
    (h : LocalControl (Controlled R k) S r a b)
    (ho : ∀ i ∈ S, ∀ j ∉ S, pick i j ∈ Controlled R k)
    (hi : i ∈ S) (hj : j ∈ S)
    (hn : pick i j ∉ Controlled R (k + (S.card - 1))) :
    a i = a j ∧ (b i = b j → r i = r j) := by
  classical
  induction S using Finset.strongInductionOn generalizing k with
  | _ S ih =>
    by_cases heq : i = j
    · subst j
      exact ⟨rfl,fun _ => rfl⟩
    have htwo : 1 < S.card := Finset.one_lt_card.mpr ⟨i,hi,j,hj,heq⟩
    obtain ⟨d,hd,hmax⟩ := Finset.exists_max_image S a ⟨i,hi⟩
    have hv := h.spread hr hmax (fun i _ => hb i)
    let p := reading r a b (a d)
    have he : p i = p j := by
      by_contra hn'
      exact hn (raise_le (by omega : k+1 ≤ k + (S.card-1)) (separated hv hi hj hn'))
    by_cases hdi : a i = a d
    · exact reading_max hdi (hb j) (hr i) he (hb i)
    let T := S.filter fun m => p m = 0
    have hsub : T ⊆ S := Finset.filter_subset _ _
    have hlt : T ⊂ S := by
      refine ⟨hsub,fun hd' => ?_⟩
      exact reading_ne (a:=a) (b:=b) (r:=r) (i:=d) rfl (hb d) (hr d)
        (Finset.mem_filter.mp (hd' hd)).2
    have hi' : p i = 0 := reading_eq_zero hdi
    have hj' : p j = 0 := he.symm.trans hi'
    have ho' : ∀ l ∈ T, ∀ m ∉ T, pick l m ∈ Controlled R (k+1) := by
      intro l hl m hm
      have hl' := Finset.mem_filter.mp hl
      by_cases hs : m ∈ S
      · apply separated hv hl'.1 hs
        exact fun h' => hm (Finset.mem_filter.mpr ⟨hs,h'.symm.trans hl'.2⟩)
      · exact raise_le (Nat.le_succ _) (ho l hl'.1 m hs)
    have h' := (h.weaken (Nat.le_succ _)).restrict hsub ho'
    apply ih T hlt h' ho' (Finset.mem_filter.mpr ⟨hi,hi'⟩)
      (Finset.mem_filter.mpr ⟨hj,hj'⟩)
    have hs := Finset.card_lt_card hlt
    exact fun he' => hn (raise_le (by omega : k+1+(T.card-1) ≤ k+(S.card-1)) he')

theorem identify (hr : ∀ i, r i ≠ 0) (hb : ∀ i, b i < a i)
    (h : LocalControl (Controlled R 0) Finset.univ r a b)
    (hn : pick i j ∉ Controlled R (Fintype.card ι - 1)) :
    r i = r j ∧ a i = a j ∧ b i = b j := by
  have ho : ∀ l ∈ (Finset.univ : Finset ι), ∀ m ∉ Finset.univ, pick l m ∈ Controlled R 0 :=
    fun _ _ m hm => False.elim (hm (Finset.mem_univ m))
  have hn' : pick i j ∉ Controlled R (0+((Finset.univ : Finset ι).card-1)) := by simpa using hn
  have hj := peel hr hb h ho (Finset.mem_univ _) (Finset.mem_univ _) hn'
  have hj' := peel hr (fun k => neg_lt_neg (hb k)) h.reflect ho
    (Finset.mem_univ _) (Finset.mem_univ _) hn'
  have he : b i = b j := neg_injective hj'.1
  exact ⟨hj.2 he,hj.1,he⟩
#print axioms peel
#print axioms identify

end Accuracy

end ADM.Slice
