import SliceLinearGroupAction
import SliceAccuracyBlock

/-! # Refining sharp representative labels to an exact legal POVM -/
noncomputable section
namespace ADM.Slice.Accuracy
open Pair Cone
open Sample.Binary (coord cross mixed_normal)
open scoped InnerProductSpace Topology
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

variable {ι σ : Type} [Fintype ι] {F : ι → Frame} {s : ι → σ} {t : σ → ι}

variable [Fintype σ] [DecidableEq σ] {ε : ℝ}

/-- A projective approximation on distinct geometries determines a nearby
legal POVM on the original Hilbert space, with the projectors as its exact
grouped effects. The fine effects inside one block may still fail to commute. -/
theorem restore_exact (hr : Function.RightInverse t s)
    (hL : ∀ i, Label F i = Label F (t (s i))) (D : Device ι)
    {Q : σ → Op D.H} (hq : SharpBlocks Q)
    (hc : ∀ u, ‖Q u - (groupDevice D s).effect u‖ ≤ ε) :
    let R := splitBlocks D s hr.surjective Q
    (∀ i, IsSelfAdjoint (R i)) ∧ (∀ i x, 0 ≤ (⟪x,R i x⟫_ℂ).re) ∧
      (∑ i, R i = 1) ∧ Compatible F R ∧
      (∀ i₀ h, Ensemble.Exact F i₀ R h) ∧ (∀ u, grouped s R u = Q u) ∧
      ∀ i, ‖R i - D.effect i‖ ≤ 2*Real.sqrt ε + ε := by
  obtain ⟨ha,hp,ht,ho,hg,he⟩ := splitBlocks_spec D s hr.surjective hq hc
  have hco : Compatible F (splitBlocks D s hr.surjective Q) := by
    intro i j hij
    have h : s i = s j := Classical.byContradiction fun hn => hij (ho i j hn)
    exact (hL i).trans (by rw [h]; exact (hL j).symm)
  exact ⟨ha,hp,ht,hco,hco.exact ht,hg,he⟩

theorem restore (hr : Function.RightInverse t s)
    (hL : ∀ i, Label F i = Label F (t (s i))) (D : Device ι)
    {Q : σ → Op D.H} (hq : SharpBlocks Q)
    (hc : ∀ u, ‖Q u - (groupDevice D s).effect u‖ ≤ ε) :
    ∃ R : ι → Op D.H, (∀ i, IsSelfAdjoint (R i)) ∧
      (∀ i x, 0 ≤ (⟪x,R i x⟫_ℂ).re) ∧ (∑ i, R i = 1) ∧ Compatible F R ∧
      ∀ i, ‖R i - D.effect i‖ ≤ 2*Real.sqrt ε + ε := by
  obtain ⟨ha,hp,ht,hco,-,-,he⟩ := restore_exact hr hL D hq hc
  exact ⟨splitBlocks D s hr.surjective Q,ha,hp,ht,hco,he⟩

#print axioms restore_exact
#print axioms restore

end ADM.Slice.Accuracy
