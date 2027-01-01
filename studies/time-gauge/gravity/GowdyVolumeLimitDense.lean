import GowdyVolumeSharpProfile

/-! # Extract a common subsequence using only a countable dense set -/
noncomputable section
namespace ADM.Gowdy.VolumeLimit
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set TopologicalSpace
variable {S T : Type} [TopologicalSpace S] [SeparableSpace S] [Nonempty S]
  [MetricSpace T] [CompleteSpace T] {f : ℕ → S → T} {g : S → T} {K : Set T}

/-- Uniform in resolution, locally in the argument. -/
def Control (f : ℕ → S → T) :=
  ∀ p : S, ∀ ε : ℝ, 0 < ε → ∀ᶠ q in 𝓝 p, ∀ n, dist (f n p) (f n q) < ε

omit [CompleteSpace T] in
theorem extract (hK : IsCompact K) (hb : ∀ n p, f n p ∈ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j : ℕ,
      CauchySeq (fun n => f (φ n) (denseSeq S j)) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let v : ℕ → ℕ → K := fun n j => ⟨f n (denseSeq S j),hb _ _⟩
  obtain ⟨y,φ,hφ,hy⟩ := CompactSpace.tendsto_subseq v
  refine ⟨φ,hφ,fun j => ?_⟩
  have hc := continuous_subtype_val.tendsto (y j)
  exact (hc.comp (tendsto_pi_nhds.mp hy j)).cauchySeq

omit [CompleteSpace T] in
theorem all_cauchy (hc : Control f) {φ : ℕ → ℕ}
    (h : ∀ j : ℕ, CauchySeq (fun n => f (φ n) (denseSeq S j))) (p : S) :
    CauchySeq (fun n => f (φ n) p) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp (hc p _ he)
  obtain ⟨j,hj⟩ := (denseRange_denseSeq S).exists_mem_open ho ⟨p,hp⟩
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (h j) _ he
  refine ⟨N,fun m hm n hn => ?_⟩
  refine lt_of_le_of_lt (dist_triangle4 _ (f (φ m) (denseSeq S j)) (f (φ n) (denseSeq S j)) _) ?_
  rw [dist_comm (f (φ n) (denseSeq S j)) (f (φ n) p)]
  linarith only [hU hj (φ m), hU hj (φ n), hN m hm n hn]

#print axioms Control
#print axioms extract
#print axioms all_cauchy

end ADM.Gowdy.VolumeLimit
