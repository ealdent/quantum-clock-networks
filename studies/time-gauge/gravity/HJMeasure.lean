import HJMeasureBounds
import HJSampling

/-! # Strong graph defects for positive configuration measures

No density or injectivity of the sampled polynomial domain is required.
The graph of any partially defined operator representing the displayed
actions has a nonzero vertical vector in its norm closure.
-/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation.Sampling
open TorusSpace MeasureTheory Filter
open scoped InnerProductSpace Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 950000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Sampling μ)

theorem probe_strong (a : R) (p : Wave) :
    Tendsto (fun k => s.embed (probe a p k)) atTop (𝓝 0) :=
  s.dominated_zero (probe a p) _ (s.mem (probeCap a p)).norm
    (fun k w => probe_bound a p k (s.q w)) (probe_zero a p)

theorem H_strong (u : Interaction) (Λ : ℝ) (N a : R) :
    Tendsto (fun k => s.embed (H u Λ N (probe a seed k))) atTop
      (𝓝 (s.embed (residue N a seed))) :=
  s.dominated _ _ _ (((s.mem (kineticCap N a)).norm).add
    (s.mem (mult (normal u Λ N).U (probeCap a seed))).norm)
    (fun k w => H_bound u Λ N a k (s.q w)) (H_probe u Λ N a seed)

theorem residue_ne (hμ : μ ≠ 0) {N : R} (hN : N ≠ 0) :
    s.embed (residue N N seed) ≠ 0 :=
  s.embed_ne hμ (fun _ => residue_ne_at hN (by rw [seed_apply]; norm_num))

/-- A single sequence with common inputs for all normals. -/
theorem graph_defect (u : Interaction) (Λ : ℝ) (N a : R) :
    Tendsto (fun k => (s.embed (probe a seed k), s.embed (H u Λ N (probe a seed k))))
      atTop (𝓝 (0, s.embed (residue N a seed))) :=
  (s.probe_strong a seed).prodMk_nhds (s.H_strong u Λ N a)

/-- This formulation also applies if the sampled input does not
determine a unique sampled output on the polynomial domain. -/
theorem vertical (u : Interaction) (Λ : ℝ) (N a : R)
    (G : Set (Lp ℂ 2 μ × Lp ℂ 2 μ))
    (h : ∀ p : Wave, (s.embed p, s.embed (H u Λ N p)) ∈ G) :
    (0, s.embed (residue N a seed)) ∈ closure G :=
  mem_closure_of_tendsto (s.graph_defect u Λ N a) (Eventually.of_forall fun _ => h _)

/-- The norm closure cannot be the graph of any partially defined
linear map, even one with a larger domain. -/
theorem no_closable (hμ : μ ≠ 0) (u : Interaction) (Λ : ℝ) {N : R} (hN : N ≠ 0)
    (T : LinearPMap ℂ (Lp ℂ 2 μ) (Lp ℂ 2 μ))
    (h : ∀ p : Wave, (s.embed p, s.embed (H u Λ N p)) ∈ T.graph) :
    ¬ ∃ T' : LinearPMap ℂ (Lp ℂ 2 μ) (Lp ℂ 2 μ), T.graph.topologicalClosure = T'.graph := by
  rintro ⟨T', e⟩
  have v : (0, s.embed (residue N N seed)) ∈ T.graph.topologicalClosure :=
    s.vertical u Λ N N _ h
  rw [e] at v
  exact s.residue_ne hμ hN (T'.graph_fst_eq_zero_snd v rfl)

/-- Symmetry already fails at the level of the pulled-back form. -/
theorem no_symmetry (hμ : μ ≠ 0) (u : Interaction) (Λ : ℝ) {N : R} (hN : N ≠ 0) :
    ¬ ∀ p r : Wave,
      ⟪s.embed (H u Λ N p), s.embed r⟫_ℂ = ⟪s.embed p, s.embed (H u Λ N r)⟫_ℂ := by
  intro hs
  let r := residue N N seed
  have h := (s.H_strong u Λ N N).inner (𝕜 := ℂ) (tendsto_const_nhds (x := s.embed r))
  have g := (s.probe_strong N seed).inner (𝕜 := ℂ)
    (tendsto_const_nhds (x := s.embed (H u Λ N r)))
  have e := tendsto_nhds_unique (h.congr (fun k => hs (probe N seed k) r)) g
  rw [inner_zero_left] at e
  exact s.residue_ne hμ hN (inner_self_eq_zero.mp e)

#print axioms probe_strong
#print axioms H_strong
#print axioms residue_ne
#print axioms graph_defect
#print axioms vertical
#print axioms no_closable
#print axioms no_symmetry
end ADM.Quantum.HJ.Oscillation.Sampling
