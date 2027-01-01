import SliceLinearRefine

/-! # Uniform recovery of all distinct geometries and repair of hidden refinements -/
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

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s : ι → σ}

/-- Use as many labels as desired internally. The setting count depends
only on the number of distinct oriented normal fields. -/
theorem stable_groups (hs : Function.Surjective s)
    (he : ∀ i j, s i = s j ↔ Label F i = Label F j) :
    ∃ (d : Finset (Test F)) (C : ℝ), d.card ≤ Fintype.card σ * (Fintype.card σ - 1) ∧
      Spans d ∧ 1 ≤ C ∧ ∀ (D : Device ι) (i₀ : ι) (h δ : ℝ),
      h ≠ 0 → 0 ≤ δ → Accurate d D i₀ h δ →
      (∀ u v, u ≠ v → ‖grouped s D.effect u * grouped s D.effect v‖ ≤ C * δ) ∧
      ∃ Q : σ → Op D.H, SharpBlocks Q ∧
        (∀ u, ‖Q u - grouped s D.effect u‖ ≤ C * δ) ∧ Refines F s D Q (C * δ) := by
  classical
  obtain ⟨t,hr⟩ := hs.hasRightInverse
  have hL (i : ι) := (he i (t (s i))).mp (hr _).symm
  obtain ⟨e,hc,hb⟩ := finite_raw_sharp (representatives F t)
  obtain ⟨A,hA,ha⟩ := Spans.lipschitz hb (representatives_injective hr he)
  let C := max A (blockConstant σ σ * A)
  let d := e.image (ungroup s)
  have hd (T) (hT : T ∈ e) : ungroup s T ∈ d := Finset.mem_image_of_mem _ hT
  refine ⟨d,C,Finset.card_image_le.trans hc,Spans.ungrouped hb hL hd,
    hA.trans (le_max_left _ _),?_⟩
  intro D i₀ h δ hh hδ ho
  have hf := (ho.fits hh hδ).group hL hd
  obtain ⟨Q,hq,hq'⟩ := ha.round_global hA hδ hf
  have hq'' (u : σ) : ‖Q u - grouped s D.effect u‖ ≤ C * δ :=
    (hq' u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)
  refine ⟨fun u v huv => (ha _ _ hδ hf u v huv).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ),Q,hq,hq'',?_⟩
  exact ⟨_,restore_exact hr hL D hq hq''⟩
#print axioms stable_groups

end Accuracy

end ADM.Slice
