import SliceLinearLipschitz
import SliceAccuracyBlockGlobal
import SliceLaunchSpot

/-! # Linear repair to exact off-shell deformation generators -/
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

variable {D : Device ι} {d : Finset (Test F)} {C δ : ℝ}

theorem Sensitivity.round [DecidableEq ι] (hc : Sensitivity R C) (hC : 1 ≤ C)
    (hδ : 0 ≤ δ) (hf : Fits R D δ)
    (hs : 4 * (Fintype.card ι : ℝ)^2 * (C * δ) < 1) :
    SharpBlocks (repair D.effect) ∧
      ∀ i, ‖repair D.effect i - D.effect i‖ ≤ 14 * (Fintype.card ι : ℝ) * (C * δ) := by
  obtain ⟨ha,ht,hp,he⟩ := repair_spec D.self D.total
    (mul_nonneg (zero_le_one.trans hC) hδ) (hc _ _ hδ hf) hs
  exact ⟨⟨ha,ht,hp⟩,he⟩

/-- A coarser all-tolerance estimate, used for the repeated-label theorem. -/
theorem Sensitivity.round_global [DecidableEq ι] (hc : Sensitivity R C) (hC : 1 ≤ C)
    (hδ : 0 ≤ δ) (hf : Fits R D δ) :
    ∃ Q : ι → Op D.H, SharpBlocks Q ∧
      ∀ i, ‖Q i - D.effect i‖ ≤ blockConstant ι ι * C * δ := by
  obtain ⟨Q,ha,_,ht,ho,hq⟩ := block_repair_global D id Function.surjective_id
    (mul_nonneg (zero_le_one.trans hC) hδ) (hc _ _ hδ hf)
  exact ⟨Q,⟨ha,ht,LaunchJensen.sharp_of_orthogonal ht ho⟩,fun i => by rw [mul_assoc]; exact hq i⟩

/-- At most n(n−1) measurement settings suffice, with a linear correction
on the original Hilbert space. These settings test the full quantum fiber. -/
theorem linear_repair [DecidableEq ι] (hin : Function.Injective (Label F)) :
    ∃ (d : Finset (Test F)) (C : ℝ), d.card ≤ Fintype.card ι * (Fintype.card ι-1) ∧
      Spans d ∧ 1 ≤ C ∧ ∀ (D : Device ι) (i₀ : ι) (h δ : ℝ), h ≠ 0 → 0 ≤ δ →
      Accurate d D i₀ h δ →
      (∀ i j, i ≠ j → ‖D.effect i * D.effect j‖ ≤ C * δ) ∧
      (4 * (Fintype.card ι : ℝ)^2 * (C * δ) < 1 →
        SharpBlocks (repair D.effect) ∧ (∀ j₀ h', Ensemble.Exact F j₀ (repair D.effect) h') ∧
        ∀ i, ‖repair D.effect i - D.effect i‖ ≤ 14 * (Fintype.card ι : ℝ) * (C * δ)) := by
  obtain ⟨d,hd,hs⟩ := finite_raw_sharp F
  obtain ⟨C,hC,hb⟩ := Spans.lipschitz hs hin
  refine ⟨d,C,hd,hs,hC,?_⟩
  intro D i₀ h δ hh hδ he
  have hf := he.fits hh hδ
  refine ⟨hb _ _ hδ hf,fun ht => ?_⟩
  obtain ⟨hq,hl⟩ := hb.round hC hδ hf ht
  exact ⟨hq,Ensemble.projective hq.product F,hl⟩
#print axioms Sensitivity.round
#print axioms Sensitivity.round_global
#print axioms linear_repair

end Accuracy

end ADM.Slice
