import SliceAccuracyProbeBase

/-! # At most n(n−1) affine tests for the whole family of rows -/
noncomputable section
namespace ADM.Slice.Accuracy
open Pair Cone
open Sample.Binary (coord cross site inclined probe)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : ι → Frame} {z : Jet}

variable [Fintype ι]

theorem finite_subfamily {α : Type} (φ : α → Test F) :
    ∃ d : Finset (α), d.card ≤ Fintype.card ι * (Fintype.card ι - 1) ∧
      ∀ T : α, raw (φ T) ∈ Submodule.span ℝ ((raw ∘ φ) '' (↑d : Set (α))) := by
  classical
  let D := (Finset.univ : Finset ι).offDiag
  let R : α → ↥D → ℝ := fun T p => raw (φ T) p.val
  let ext : (↥D → ℝ) →ₗ[ℝ] Row ι :=
    { toFun := fun y p => if hp : p ∈ D then y ⟨p,hp⟩ else 0
      map_add' := by
        intro x y
        funext p
        by_cases hp : p ∈ D <;> simp [hp]
      map_smul' := by
        intro c x
        funext p
        by_cases hp : p ∈ D <;> simp [hp] }
  have hR (T : α) : ext (R T) = raw (φ T) := by
    funext p
    change (if hp : p ∈ D then raw (φ T) p else 0) = raw (φ T) p
    rcases p with ⟨i,j⟩
    by_cases h : i = j
    · subst j
      simp [raw_diag]
    · simp [D,h]
  obtain ⟨d,hd,hs⟩ := finite_tests R
  refine ⟨d, ?_, ?_⟩
  · simp only [Fintype.card_coe,D,Finset.offDiag_card,Finset.card_univ] at hd
    rw [Nat.mul_sub,Nat.mul_one]
    exact hd
  · let M := Submodule.span ℝ ((raw ∘ φ) '' (↑d : Set (α)))
    have hm : Submodule.span ℝ (R '' (↑d : Set (α))) ≤ M.comap ext := by
      apply Submodule.span_le.mpr
      rintro _ ⟨T,hT,rfl⟩
      change ext (R T) ∈ M
      rw [hR]
      exact Submodule.subset_span ⟨T,hT,rfl⟩
    intro T
    have ht : ext (R T) ∈ M := hm (hs T)
    rwa [hR] at ht

theorem finite_raw_sharp (F : ι → Frame) :
    ∃ d : Finset (Test F), d.card ≤ Fintype.card ι * (Fintype.card ι - 1) ∧
      ∀ T : Test F, raw T ∈ Submodule.span ℝ (raw '' (↑d : Set (Test F)))  :=
  finite_subfamily (F:=F) id

theorem finite_raw (F : ι → Frame) :
    ∃ d : Finset (Test F), d.card ≤ Fintype.card ι ^ 2 ∧
      ∀ T : Test F, raw T ∈ Submodule.span ℝ (raw '' (↑d : Set (Test F))) := by
  obtain ⟨d,hd,hs⟩ := finite_raw_sharp F
  exact ⟨d,hd.trans (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)),hs⟩

#print axioms finite_subfamily
#print axioms finite_raw_sharp
#print axioms finite_raw
end ADM.Slice.Accuracy
