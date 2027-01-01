import SplitSemiUniformLimit

/-! # Uniform semiclassical estimates on compact sets of configurations -/
noncomputable section
namespace ADM.Split.Semi.Test
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM (Slot)
open Moment (CellPoly)

variable {n : ℕ}

/-- A single threshold works on any compact set for this fixed test and input. -/
theorem uniform_compact (t : Test n) (v : CellPoly) {S : Set (Config n Slot)}
    (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ x ∈ S, t.error d x v < ε := by
  have h : ∀ᶠ z : ℝ × Config n Slot in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝ˢ S,
      t.error z.1 z.2 v < ε := by
    refine hS.mem_prod_nhdsSet_of_forall (fun q _ => ?_)
    exact (t.error_limit v tendsto_fst tendsto_snd).eventually (gt_mem_nhds hε)
  exact h.curry.mono fun _ hd => hd.self_of_nhdsSet

theorem uniform (t : Test n) (v : CellPoly) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ x : Config n Slot, (∀ a, |x a| ≤ B) → t.error d x v < ε := by
  have hS : IsCompact (Set.Icc (fun _ : Addr n Slot => -B) (fun _ => B)) := isCompact_Icc
  refine (t.uniform_compact v hS hε).mono fun d hd x hx => hd x ?_
  exact ⟨fun i => (abs_le.mp (hx i)).1,fun i => (abs_le.mp (hx i)).2⟩

#print axioms uniform_compact
#print axioms uniform

end ADM.Split.Semi.Test
