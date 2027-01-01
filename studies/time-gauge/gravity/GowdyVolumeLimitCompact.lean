import GowdyVolumeLimitDense

/-! # Joint convergence on every compact set of clock readings -/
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


omit [Nonempty S] [SeparableSpace S] [CompleteSpace T] in
theorem locally (hc : Control f) (ht : ∀ p, Tendsto (fun n => f n p) atTop (𝓝 (g p))) :
    TendstoLocallyUniformly f g atTop := by
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε hε p
  have h : 0 < ε/4 := by positivity
  refine ⟨{q | ∀ n, dist (f n p) (f n q) < ε/4},hc p _ h,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (ht p) _ h] with n hn q hq
  have hu : dist (g p) (g q) ≤ ε/4 :=
    le_of_tendsto ((ht p).dist (ht q)) (Eventually.of_forall fun m => (hq m).le)
  refine lt_of_le_of_lt (dist_triangle4 _ (g p) (f n p) _) ?_
  rw [dist_comm (g q) (g p),dist_comm (g p) (f n p)]
  linarith only [hu,hn,hq n,hε]

theorem compact (hK : IsCompact K) (hb : ∀ n p, f n p ∈ K) (hc : Control f) :
    ∃ (φ : ℕ → ℕ) (g : S → T), StrictMono φ ∧
      (∀ p, Tendsto (fun n => f (φ n) p) atTop (𝓝 (g p))) ∧
      TendstoLocallyUniformly (f ∘ φ) g atTop := by
  obtain ⟨φ,hφ,ht⟩ := extract hK hb
  choose g hg using fun p => cauchySeq_tendsto_of_complete (all_cauchy hc ht p)
  refine ⟨φ,g,hφ,hg,locally ?_ hg⟩
  exact fun p ε hε => (hc p ε hε).mono fun _ he n => he (φ n)

#print axioms locally
#print axioms compact

end ADM.Gowdy.VolumeLimit
