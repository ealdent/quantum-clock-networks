import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Finite sampling and uniform transfer to arbitrary real linear readouts -/
noncomputable section
namespace ADM.Slice.Accuracy

variable {J K : Type}

/-- Choose actual sample indices spanning the family. This works even when
there are no indices or no coordinates. -/
theorem finite_tests [Fintype J] (f : K → J → ℝ) :
    ∃ S : Finset K, S.card ≤ Fintype.card J ∧
      ∀ k, f k ∈ Submodule.span ℝ (f '' (↑S : Set K)) := by
  classical
  obtain ⟨v,hv,hsp,-⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range f)
  choose a ha using hv
  refine ⟨Finset.univ.image a, ?_, ?_⟩
  · apply Finset.card_image_le.trans
    rw [Finset.card_univ,Fintype.card_fin,← Module.finrank_pi ℝ]
    exact Submodule.finrank_le _
  · have hle : Set.range v ⊆ f '' (↑(Finset.univ.image a) : Set K) := by
      rintro _ ⟨i,rfl⟩
      exact ⟨a i, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,ha i⟩
    intro k
    apply Submodule.span_mono hle
    rw [hsp]
    exact Submodule.subset_span (Set.mem_range_self k)

/-- The same constant works in every target and for every linear readout.
In particular it is independent of operator dimension and of tolerance. -/
theorem bounded_by_tests {f : K → J → ℝ} {S : Set K} {g : J → ℝ}
    (hg : g ∈ Submodule.span ℝ (f '' S)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
      (L : (J → ℝ) →ₗ[ℝ] B) (δ : ℝ), 0 ≤ δ → (∀ k ∈ S, ‖L (f k)‖ ≤ δ) → ‖L g‖ ≤ C*δ := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k,hk,rfl⟩ := hx
    refine ⟨1,one_pos,?_⟩
    intro B _ _ L δ _ ht
    simpa only [one_mul] using ht k hk
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro B _ _ L δ hδ _
    simpa only [map_zero,norm_zero,one_mul] using hδ
  | add x y _ _ ihx ihy =>
    obtain ⟨C,hC,hx⟩ := ihx
    obtain ⟨D,hD,hy⟩ := ihy
    refine ⟨C+D,add_pos hC hD,?_⟩
    intro B _ _ L δ hδ ht
    rw [map_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hx L δ hδ ht) (hy L δ hδ ht))
  | smul a x _ ih =>
    obtain ⟨C,hC,hx⟩ := ih
    refine ⟨1+‖a‖*C,add_pos_of_pos_of_nonneg one_pos (mul_nonneg (norm_nonneg _) hC.le),?_⟩
    intro B _ _ L δ hδ ht
    rw [map_smul,norm_smul,add_mul,one_mul,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hx L δ hδ ht) (norm_nonneg _)).trans
      (le_add_of_nonneg_left hδ)

/-- Annihilator separation, with no finiteness assumption on the coefficient index. -/
theorem span_of_annihilator (S : Set (J → ℝ)) (g : J → ℝ)
    (he : ∀ L : (J → ℝ) →ₗ[ℝ] ℝ, (∀ v ∈ S, L v = 0) → L g = 0) :
    g ∈ Submodule.span ℝ S := by
  by_contra hn
  obtain ⟨L,hg,hL⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  apply hg
  apply he
  intro v hv
  rw [← Submodule.mem_bot ℝ,← hL]
  exact ⟨v,Submodule.subset_span hv,rfl⟩

#print axioms finite_tests
#print axioms bounded_by_tests
#print axioms span_of_annihilator
end ADM.Slice.Accuracy
