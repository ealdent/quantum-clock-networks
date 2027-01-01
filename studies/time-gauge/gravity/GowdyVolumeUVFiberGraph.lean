import GowdyHistoryShift

/-! # Direct integral of linear relations on momentum fibres

The graph condition is imposed almost everywhere. Only countably many
sections enter the proof of closedness, so a common subsequence suffices
without separability or a choice of measurable bases.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVGraph
open MeasureTheory History Filter Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Pairs of square-integrable sections satisfying the fibre relation almost everywhere. -/
def direct (G : ℝ → Submodule ℂ (E × E)) : Submodule ℂ (Kin E × Kin E) where
  carrier := {p | ∀ᵐ k : ℝ, (p.1 k, p.2 k) ∈ G k}
  zero_mem' := by
    change ∀ᵐ k : ℝ, ((0 : Kin E) k, (0 : Kin E) k) ∈ G k
    filter_upwards [Lp.coeFn_zero E 2 (volume : Measure ℝ)] with k hk
    rw [hk]
    exact (G k).zero_mem
  add_mem' := by
    intro p q hp hq
    change ∀ᵐ k : ℝ, ((p.1 + q.1) k, (p.2 + q.2) k) ∈ G k
    filter_upwards [hp,hq,Lp.coeFn_add p.1 q.1,Lp.coeFn_add p.2 q.2] with k hk hl hx hy
    rw [hx,hy]
    exact (G k).add_mem hk hl
  smul_mem' := by
    intro c p hp
    change ∀ᵐ k : ℝ, ((c • p.1) k, (c • p.2) k) ∈ G k
    filter_upwards [hp,Lp.coeFn_smul c p.1,Lp.coeFn_smul c p.2] with k hk hx hy
    rw [hx,hy]
    exact (G k).smul_mem c hk

theorem direct_mem (G : ℝ → Submodule ℂ (E × E)) (x y : Kin E) :
    (x,y) ∈ direct G ↔ ∀ᵐ k : ℝ, (x k, y k) ∈ G k := Iff.rfl

theorem direct_closed (G : ℝ → Submodule ℂ (E × E))
    (hc : ∀ᵐ k : ℝ, IsClosed (G k : Set (E × E))) :
    IsClosed (direct G : Set (Kin E × Kin E)) := by
  apply IsSeqClosed.isClosed
  intro q p hq hp
  have hx : Tendsto (fun n => (q n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hp
  have hy : Tendsto (fun n => (q n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hp
  obtain ⟨φ,hφ,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  obtain ⟨ψ,hψ,hb⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hy.comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
  have he : ∀ᵐ k : ℝ, ∀ n, ((q n).1 k, (q n).2 k) ∈ G k := ae_all_iff.mpr hq
  change ∀ᵐ k : ℝ, (p.1 k, p.2 k) ∈ G k
  filter_upwards [hc,ha,hb,he] with k hclosed h₁ h₂ hm
  exact hclosed.mem_of_tendsto ((h₁.comp hψ.tendsto_atTop).prodMk_nhds h₂)
    (Eventually.of_forall fun n => hm (φ (ψ n)))

theorem direct_symm (G : ℝ → Submodule ℂ (E × E))
    (hs : ∀ᵐ k : ℝ, ∀ x y z w : E, (x,y) ∈ G k → (z,w) ∈ G k →
      ⟪y,z⟫_ℂ = ⟪x,w⟫_ℂ)
    (x y z w : Kin E) (hx : (x,y) ∈ direct G) (hz : (z,w) ∈ direct G) :
    ⟪y,z⟫_ℂ = ⟪x,w⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hs,(direct_mem G x y).mp hx,(direct_mem G z w).mp hz] with k hk h₁ h₂
  exact hk _ _ _ _ h₁ h₂

#print axioms direct
#print axioms direct_mem
#print axioms direct_closed
#print axioms direct_symm

end ADM.Gowdy.VolumeUVGraph
