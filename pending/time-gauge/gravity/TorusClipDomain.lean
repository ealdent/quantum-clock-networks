import TorusClipCompact

/-! # A common compact analytic domain for oscillator amplitudes and their cutoffs -/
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

theorem domain_iff : d ∈ domain s a ↔ |d.1-s| ≤ a ∧
    (‖d.2.1.1‖ ≤ a ∧ ‖d.2.1.2‖ ≤ a) ∧ (‖d.2.2.1‖ ≤ a ∧ ‖d.2.2.2‖ ≤ a) := by
  simp only [domain,Metric.mem_closedBall,dist_eq_norm,Prod.norm_def,Prod.fst_sub,
    Prod.snd_sub,sub_zero,max_le_iff,Real.norm_eq_abs]

theorem weaken_mem (h : d ∈ domain s a) : weaken d ∈ domain s a := by
  rw [domain_iff] at h ⊢
  exact ⟨h.1,⟨h.2.1.1,(LatticeAtlas.lighter_norm _).trans h.2.1.2⟩,
    h.2.2.1,(LatticeAtlas.lighter_norm _).trans h.2.2.2⟩

theorem compact_subset (s a : ℝ) : compactSet s a ⊆ domain s a :=
  closure_minimal (image_subset_iff.mpr (fun _ h => weaken_mem h)) Metric.isClosed_closedBall

structure Window (u : Atlas s c) (a : ℝ) : Prop where
  pos : 0 < a
  inside : ∀ d ∈ domain s a, Ball s u.t d

theorem window_exists (u : Atlas s c) : ∃ a : ℝ, Window u a := by
  obtain ⟨a,ha,h⟩ := Metric.mem_nhds_iff.mp (show {d | Ball s u.t d} ∈ 𝓝 (s,0,0) from u.near)
  exact ⟨a/2,half_pos ha,fun _ hd => h (Metric.closedBall_subset_ball (half_lt_self ha) hd)⟩

theorem Window.analytic (ha : Window u a) :
    ∀ y ∈ compactSet s a, AnalyticAt ℝ u.hw y :=
  fun _ hy => u.analytic_hw (ha.inside _ (compact_subset s a hy))

#print axioms window_exists
#print axioms Window.analytic

end ADM.Quantum.TorusAtlas.Clip
