import ClockFlow.ScatteringCore

/-! Passing from limits of individual effects to uniform convergence
of all readout sets on a finite code. -/
noncomputable section
namespace ClockFlow.Scattering
open Set Filter Topology Metric
variable {D I : Type*} [MetricSpace D] {l : Filter I} {A : I → Set D} {S K : Set D}

def inside (A S : Set D) (ε : ℝ) := ∀ x ∈ A, ∃ y ∈ S, dist x y < ε

def Access (A : I → Set D) (l : Filter I) (S : Set D) :=
  ∀ ε > 0, ∀ᶠ t in l, inside (A t) S ε ∧ inside S (A t) ε

theorem all_inputs (h : IsCompact S)
    (p : ∀ x ∈ S, ∀ ε > 0, ∀ᶠ i in l, ∃ y ∈ A i, dist x y < ε)
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ i in l, inside S (A i) ε := by
  have c : S ⊆ ⋃ x : S, ball (x : D) (ε/2) := fun x u =>
    mem_iUnion.mpr ⟨⟨x,u⟩,mem_ball_self (half_pos e)⟩
  obtain ⟨t,u⟩ := h.elim_finite_subcover _ (fun _ => isOpen_ball) c
  have m : ∀ᶠ i in l, ∀ z ∈ t, ∃ y ∈ A i, dist (z:D) y < ε/2 :=
    t.finite_toSet.eventually_all.mpr (fun z _ => p _ z.property _ (half_pos e))
  filter_upwards [m] with i v
  intro x j
  obtain ⟨z,b⟩ := mem_iUnion.mp (u j)
  obtain ⟨q,r⟩ := mem_iUnion.mp b
  obtain ⟨y,g,d⟩ := v z q
  exact ⟨y,g,(dist_triangle x (z:D) y).trans_lt (by linarith [mem_ball.mp r])⟩

theorem every_limit [l.IsCountablyGenerated] (h : IsCompact K) (b : ∀ i, A i ⊆ K)
    (p : ∀ (u : ℕ → I) (x : ℕ → D) (y : D), Tendsto u atTop l →
      (∀ n, x n ∈ A (u n)) → Tendsto x atTop (𝓝 y) → y ∈ S)
    {ε : ℝ} (e : 0<ε) :
    ∀ᶠ i in l, inside (A i) S ε := by
  by_contra r
  obtain ⟨u,v,m⟩ := frequently_iff_seq_forall.mp (not_eventually.mp r)
  unfold inside at m
  push_neg at m
  choose x a w using m
  obtain ⟨y,_,f,s,q⟩ := h.tendsto_subseq (fun i => b _ (a i))
  have j := p _ (x ∘ f) _ (v.comp s.tendsto_atTop) (fun i => a _) q
  obtain ⟨n,k⟩ := (Metric.tendsto_nhds.mp q ε e).exists
  exact (w (f n) y j).not_gt k

theorem code_limit [l.IsCountablyGenerated] (h : IsCompact K) (b : ∀ i, A i ⊆ K)
    (c : IsCompact S)
    (p : ∀ (u : ℕ → I) (x : ℕ → D) (y : D), Tendsto u atTop l →
      (∀ n, x n ∈ A (u n)) → Tendsto x atTop (𝓝 y) → y ∈ S)
    (q : ∀ x ∈ S, ∀ ε > 0, ∀ᶠ i in l, ∃ y ∈ A i, dist x y < ε) :
    Access A l S :=
  fun _ e => (every_limit h b p e).and (all_inputs c q e)

end ClockFlow.Scattering
