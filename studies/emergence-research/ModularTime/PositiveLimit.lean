import ModularTime.DyadicPhase

namespace ModularTime.Orientation
open Real Set MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem positive_fatou {g : ℝ → Ω → ℝ} {f : Ω → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : AEStronglyMeasurable f μ) (pos : 0 ≤ᶠ[ae μ] f)
    (limit : ∀ x, Tendsto (fun h => g h x) (𝓝[>] 0) (𝓝 (f x)))
    (controlled : ∀ᶠ h in 𝓝[>] (0:ℝ), Integrable (g h) μ ∧ 0 ≤ᶠ[ae μ] g h ∧
      (∫ x, g h x ∂μ) ≤ C) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C := by
  obtain ⟨s,lim,hs⟩ := exists_seq_forall_of_frequently (controlled.frequently)
  let G : ℕ → Ω → ENNReal := fun n x => ENNReal.ofReal (g (s n) x)
  have e (x : Ω) : liminf (fun n => G n x) atTop = ENNReal.ofReal (f x) :=
    (ENNReal.tendsto_ofReal ((limit x).comp lim)).liminf_eq
  have u := lintegral_liminf_le' (μ := μ) (f := G)
    (fun n => (hs n).1.aemeasurable.ennreal_ofReal)
  simp_rw [e] at u
  have b : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C := by
    refine u.trans (liminf_le_of_frequently_le' (Eventually.frequently
      (Eventually.of_forall fun n => ?_)))
    have a := ofReal_integral_eq_lintegral_ofReal (hs n).1 (hs n).2.1
    exact a.ge.trans (ENNReal.ofReal_le_ofReal (hs n).2.2)
  have i : Integrable f μ :=
    ⟨hf,(hasFiniteIntegral_iff_ofReal pos).mpr (b.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨i,(ENNReal.ofReal_le_ofReal_iff hC).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal i pos]

end
end ModularTime.Orientation
