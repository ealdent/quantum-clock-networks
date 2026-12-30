import TorusClipSectionMap

/-! # Uniform continuity in the clock for saturated coordinates and all sections -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}

theorem Window.modulus (ha : Window u a) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ r t : ℝ, |r-s| ≤ a → |t-s| ≤ a → dist r t < δ →
      ∀ x p : Coord, ‖x‖ ≤ a → ‖p‖ ≤ a → |u.H (r,x,p) - u.H (t,x,p)| < ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    ((compact s a).uniformContinuousOn_of_continuous ha.cont) ε he
  refine ⟨δ,hδ,?_⟩
  intro r t hr ht hrt x p hx hp
  have hm (v : ℝ) (hv : |v-s| ≤ a) : weaken (v,x,p) ∈ compactSet s a :=
    mem_compactSet (domain_iff.mpr ⟨hv,by rwa [Prod.norm_def,max_le_iff] at hx,
      by rwa [Prod.norm_def,max_le_iff] at hp⟩)
  have heq : dist (weaken (r,x,p)) (weaken (t,x,p)) = dist r t := by
    simp only [weaken_apply,Prod.dist_eq,dist_self ,max_eq_left dist_nonneg]
  rw [← Real.dist_eq]
  exact h _ (hm _ hr) _ (hm _ ht) (heq.trans_lt hrt)

theorem norm_bound (ha : 0 < a) (z : Slots) : ‖bound ha z‖ ≤ a := by
  rw [Prod.norm_def,max_le_iff]
  exact bounds ha z

#print axioms Window.modulus

end ADM.Quantum.TorusAtlas.Clip
