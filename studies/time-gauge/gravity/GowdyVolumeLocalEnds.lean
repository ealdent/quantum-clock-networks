import GowdyVolumeLocalSymmetry

/-! # Endpoint decay is a consequence of the intrinsic equations -/

noncomputable section
namespace ADM.Gowdy.VolumeLocal
open Filter Set MeasureTheory History
open VolumeProp VolumeFlow VolumeTrace VolumeCurrent VolumeChart VolumeUnitary
open VolumeLocalClosed (HasLocal)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {A : Model E}
  (G : Factor A F)
  {X Y : Data G}

omit [CompleteSpace E] in
private theorem tends_zero {u : ℝ → E} {l : Filter ℝ}
    (h : Tendsto (fun t => ⟪u t,u t⟫_ℂ) l (𝓝 0)) : Tendsto u l (𝓝 0) := by
  have hn : Tendsto (fun t => ‖u t‖ ^ 2) l (𝓝 0) := by
    exact ((Complex.continuous_re.tendsto _).comp h).congr fun _ =>
      inner_self_eq_norm_sq (𝕜 := ℂ) _
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hn.sqrt

variable {G}

/-- In particular no matching or decay condition needs to be supplied
at either end of the log-area line. -/
theorem Local.representative (h : Local G X Y) :
    ∃! u : ℝ → E, Continuous u ∧ (u =ᵐ[volume] fun t => (X.val t).ofLp.1) ∧
      (∀ a b, u b - u a = ∫ t in a..b, rate G t (X.val t) (Y.val t)) ∧
      Tendsto u atBot (𝓝 0) ∧ Tendsto u atTop (𝓝 0) := by
  obtain ⟨u,hc,hu,hd⟩ := h.2.2
  obtain ⟨hb,ht,_⟩ := by_parts G h h hu hu hd hd
  refine ⟨u,⟨hc,hu,hd,tends_zero hb,tends_zero ht⟩,?_⟩
  rintro v ⟨hv,he,_⟩
  exact Measure.eq_of_ae_eq (he.trans hu.symm) hv hc

#print axioms Local.representative

end ADM.Gowdy.VolumeLocal
