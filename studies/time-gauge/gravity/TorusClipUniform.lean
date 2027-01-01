import TorusClipDomain

/-! # Cutoff convergence on a whole ball of normalized chart inputs -/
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

theorem cutoff_mem (S : Finset Site) (h : d ∈ domain s a) :
    cutoff S d ∈ domain s a := by
  rw [domain_iff] at h ⊢
  exact ⟨h.1,⟨h.2.1.1,(LatticeAtlas.trim_norm _ _).trans h.2.1.2⟩,
    h.2.2.1,(LatticeAtlas.trim_norm _ _).trans h.2.2.2⟩

theorem distance_zero (s a : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ S in atTop, ∀ y ∈ domain s a, dist (weaken (cutoff S y)) (weaken y) < ε := by
  let M := |a| + ‖((s,0,0) : State)‖ + 1
  have hm : 0 < M := by unfold M; positivity
  have hf := (Metric.tendsto_nhds (a:=weaken) (u:=fun S => weaken.comp (cutoff S))).mp
    operator_limit (ε/M) (div_pos he hm)
  filter_upwards [hf] with S hS y hy
  change ‖weaken.comp (cutoff S) - weaken‖ < ε/M at hS
  rw [lt_div_iff₀ hm] at hS
  have hy' : ‖y‖ ≤ M := by
    have h := Metric.mem_closedBall.mp hy
    rw [dist_eq_norm] at h
    exact (norm_le_norm_sub_add y ((s,0,0):State)).trans (by unfold M; linarith [le_abs_self a])
  rw [dist_eq_norm]
  exact (((weaken.comp (cutoff S) - weaken).le_opNorm y).trans
    (mul_le_mul_of_nonneg_left hy' (norm_nonneg _))).trans_lt hS

theorem uniform_sections {E : Type} [PseudoMetricSpace E] {F : State → E}
    (hc : ContinuousOn F (compactSet s a)) :
    UniformOn (domain s a) (fun S y => F (weaken (cutoff S y))) (fun y => F (weaken y)) := by
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := (Metric.uniformContinuousOn_iff.mp
    ((compact s a).uniformContinuousOn_of_continuous hc)) ε hε
  filter_upwards [distance_zero s a hδ] with S hS y hy
  exact h _ (mem_compactSet (cutoff_mem S hy)) _ (mem_compactSet hy) (hS _ hy)

#print axioms uniform_sections

end ADM.Quantum.TorusAtlas.Clip
