import HJJetProbe
import HJMeasureWeighted

/-! # Convergence of the same fixed derivatives in sampled L² -/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation
open TorusSpace Wheeler MeasureTheory Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 950000

theorem Family.majorized {F : ℕ → Wave} {p : Wave} (h : Family F p) :
    Majorized (fun k z => (F k).val z) := by
  induction h with
  | fixed p => exact Majorized.fixed p
  | add _ _ hf hg => exact hf.add hg
  | scale _ c hf => exact (Majorized.const c).mul hf
  | weight _ s a hf =>
    simp only [mult_apply]
    have g : Majorized (fun k z =>
        (region.calculus.value z (region.constant (s.weight k) * a) : ℂ)) := by
      change Majorized (fun k z =>
        (avg (region.read z (region.constant (s.weight k) * a)) : ℂ))
      simp only [map_mul (region.read _), Region.read_const]
      exact Majorized.local_avg a s.weight s.bound
    exact g.mul hf

namespace Sampling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Sampling μ)

def StrongJets (F : ℕ → Wave) (p : Wave) : Prop :=
  ∀ ws : List (Fields J), Tendsto (fun k => s.embed (jet (F k) ws)) atTop
    (𝓝 (s.embed (jet p ws)))

theorem family_jets {F : ℕ → Wave} {p : Wave} (h : Family F p) : s.StrongJets F p :=
  fun ws => s.strong_of_majorized _ _ (h.jets ws).majorized (h.jets ws).limit

theorem jet_graph (u : Interaction) (Λ : ℝ) (N a : R) :
    s.StrongJets (probe a seed) 0 ∧
      s.StrongJets (fun k => H u Λ N (probe a seed k)) (residue N a seed) :=
  ⟨s.family_jets (probe_family a seed), s.family_jets (H_family u Λ N a)⟩

/-- The limiting output already has a nonzero zeroth component.
No choice of representatives of almost-everywhere classes is made. -/
theorem jet_defect (hμ : μ ≠ 0) (u : Interaction) (Λ : ℝ) {N : R} (hN : N ≠ 0) :
    ∃ (F : ℕ → Wave) (p : Wave), s.embed p ≠ 0 ∧ s.StrongJets F 0 ∧
      s.StrongJets (fun k => H u Λ N (F k)) p :=
  ⟨probe N seed, residue N N seed, s.residue_ne hμ hN, s.jet_graph u Λ N N⟩

#print axioms Family.majorized
#print axioms family_jets
#print axioms jet_graph
#print axioms jet_defect
end Sampling
end ADM.Quantum.HJ.Oscillation
