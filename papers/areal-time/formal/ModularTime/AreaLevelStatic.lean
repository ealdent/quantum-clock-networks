import ModularTime.AreaLevelDetect

/-! A pointwise limit of probability profiles produced with finitely many
frequencies has no moving upper edge. Every maximizing slope is zero. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Level
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {P I W : Type*} [TopologicalSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {u : P → ℝ → ℝ} {l : Filter W} [l.NeBot] {S : Finset I} {C : ℝ}

def Few (l : Filter W) (S : Finset I) (μ : Measure P) (u : P → ℝ → ℝ) : Prop :=
  ∀ b : ℝ, ∃ (c : W → I → ℂ) (k : W → I → ℝ),
    ∀ t, Tendsto (wave S c k t) l (𝓝 (↑(score μ u b t) : ℂ))

theorem static_max (h : Few l S μ u) (hc : ∀ t, Continuous (fun p => u p t))
    (hp : 0 < C) (hl : ∀ p t, u p t ≤ u p 0+C*|t|)
    {M : ℝ} (hm : ∀ p, u p 0 ≤ M) (p : P) (t : ℝ) : u p t ≤ M := by
  by_contra! ht
  obtain ⟨b,hb,h₁⟩ := exists_between ht
  obtain ⟨c,k,hg⟩ := h b
  have h₀ (s : ℝ) (hs : |s| < (b-M)/C) : (↑(score μ u b s) : ℂ)=0 := by
    rw [Complex.ofReal_eq_zero,detects (hc s)]
    intro q
    linarith only [hl q s,hm q,(lt_div_iff₀ hp).mp hs]
  have hx := limit_zero (div_pos (sub_pos.mpr hb) hp) S c k
    (fun s => (↑(score μ u b s) : ℂ)) hg h₀ t
  exact h₁.not_ge ((detects (hc t)).mp (Complex.ofReal_eq_zero.mp hx) p)

theorem static_slope (h : Few l S μ u) (hc : ∀ t, Continuous (fun p => u p t))
    (hp : 0 < C) (hl : ∀ p t, u p t ≤ u p 0+C*|t|)
    {p : P} (hm : ∀ q, u q 0 ≤ u p 0)
    {d : ℝ} (hd : HasDerivAt (u p) d 0) : d=0 := by
  have hw : IsLocalMax (u p) 0 :=
    Eventually.of_forall fun t => static_max h hc hp hl hm p t
  exact hw.hasDerivAt_eq_zero hd

end ModularTime.Gowdy.HistoryReader.Level
