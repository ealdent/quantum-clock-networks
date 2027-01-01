import SliceLinearFlat

/-! # A row detecting every return through an inequivalent geometry -/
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
variable {B : Submodule ℝ (Row ι)}

omit [Fintype ι] in
theorem positive_combination (f g : ι → ℝ) (S : Finset ι) :
    ∃ c : ℝ, ∀ j ∈ S, 0 < f j → 1 ≤ c * f j + g j := by
  classical
  by_cases he : S.Nonempty
  · obtain ⟨k,_,hk⟩ := Finset.exists_max_image S (fun j => (1-g j) / f j) he
    exact ⟨(1-g k) / f k,fun j hj hp =>
      sub_le_iff_le_add.mp ((div_le_iff₀ hp).mp (hk j hj))⟩
  · exact ⟨0,fun _ hj => (he ⟨_,hj⟩).elim⟩

/-- A positive linear combination on the active coordinates may have zeros.
Repeat on those zeros and scale the first witness to dominate the second. -/
theorem expose (hdiag : ∀ y ∈ B, ∀ i, y (i,i) = 0)
    (ht : ∀ T : Test F, raw T ∈ B) (hi : i ∈ S) :
    ∃ x ∈ B, ∀ j ∈ S, Label F i ≠ Label F j → 1 ≤ pairSum x i j := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : ∀ j ∈ S, Label F i = Label F j
    · exact ⟨0,B.zero_mem,fun j hj h => (h (he j hj)).elim⟩
    have hnf : ¬ FlatAt B i S := by
      intro h
      apply he
      intro j hj
      funext z
      exact (h.force hi hj z.property (fun T _ => ht T)).1
    unfold FlatAt at hnf
    push Not at hnf
    obtain ⟨u,hu,hp,j,hj,hne⟩ := hnf
    let U := S.filter fun l => pairSum u i l = 0
    have hlt : U ⊂ S := by
      refine ⟨Finset.filter_subset _ _,fun h => ?_⟩
      exact hne (Finset.mem_filter.mp (h hj)).2
    have hi' : i ∈ U := Finset.mem_filter.mpr ⟨hi,by simp [pairSum,hdiag _ hu]⟩
    obtain ⟨v,hv,hg⟩ := ih U hlt hi'
    obtain ⟨c,hc⟩ := positive_combination (pairSum u i) (pairSum v i) S
    refine ⟨c • u + v,B.add_mem (B.smul_mem _ hu) hv,?_⟩
    intro l hl hne'
    rw [show pairSum (c • u + v) i l = c * pairSum u i l + pairSum v i l by
      simp only [pairSum,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring]
    rcases (hp l hl).eq_or_lt with h | h
    · rw [← h,mul_zero,zero_add]
      exact hg _ (Finset.mem_filter.mpr ⟨hl,h.symm⟩) hne'
    · exact hc l hl h
#print axioms positive_combination
#print axioms expose

end Accuracy

end ADM.Slice
