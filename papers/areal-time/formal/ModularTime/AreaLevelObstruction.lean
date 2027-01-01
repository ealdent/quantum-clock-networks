import ModularTime.AreaLevelStatic
import ModularTime.AreaLevelMaximum

/-! No compact limiting probability space with the conditional angular law
can have every threshold observable obtained from finitely many frequencies. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Level
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {P I W : Type*} [TopologicalSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] [CompactSpace P] [Nonempty P]
    {μ : Measure P} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {u : P → ℝ → ℝ} {z : P → ℝ} {C : ℝ} {q : ℕ}

theorem no_few (hc : ∀ t, Continuous (fun p => u p t)) (hz : Continuous z)
    (hp : 0 < C) (hl : ∀ p t, u p t ≤ u p 0+C*|t|)
    (hd : ∀ p, HasDerivAt (u p) (z p) 0)
    (h : Conditional μ (fun p => u p 0) z q) (l : Filter W) [l.NeBot] (S : Finset I) :
    ¬Few l S μ u := by
  intro hf
  obtain ⟨a,b,ha,hb,hw⟩ := width (covers h (hc 0)) (hc 0) hz
  have h₁ := static_slope hf hc hp hl ha (hd a)
  have h₂ := static_slope hf hc hp hl hb (hd b)
  linarith only [hw,h₁,h₂,pi_pos]

end ModularTime.Gowdy.HistoryReader.Level
