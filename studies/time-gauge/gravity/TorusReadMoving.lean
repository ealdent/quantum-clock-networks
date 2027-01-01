import TorusReadRamp

/-! # Convergence of the observed derivative while both cutoff and time vary -/
noncomputable section
namespace ADM.Quantum.TorusRead
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral ket ket_unit)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 950000


variable {α : Type} {l : Filter α} {s a b : ℝ}

private theorem moving {V : Type} [NormedAddCommGroup V] {F : α → ℝ → V} {f : ℝ → V}
    (hs : s ∈ Ioo a b) (hc : ContinuousAt f s)
    (hu : ∀ ε > 0, ∀ᶠ i in l, ∀ r ∈ Icc a b, ‖F i r - f r‖ < ε) :
    Tendsto (fun p : α × ℝ => F p.1 p.2) (l ×ˢ 𝓝 s) (𝓝 (f s)) := by
  have hz : Tendsto (fun p : α × ℝ => F p.1 p.2 - f p.2) (l ×ˢ 𝓝 s) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    have ht : ∀ᶠ t in 𝓝 s, t ∈ Icc a b := Icc_mem_nhds hs.1 hs.2
    filter_upwards [(hu ε he).prod_mk ht] with p hp
    rw [dist_zero_right]
    exact hp.1 p.2 hp.2
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hz.add (hc.tendsto.comp tendsto_snd)


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
attribute [local instance] TorusUnitary.Path.realE

variable (A : Path E) (κ : ℝ) (p x : E)

theorem derivative_limit (F : α → Path E) (hs : s ∈ Ioo a b)
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ r ∈ Icc a b, ‖(F i).H r - A.H r‖ < ε) :
    Tendsto (fun z : α × ℝ => deriv (read (F z.1) κ s p x) z.2)
      (l ×ˢ 𝓝 s) (𝓝 (deriv (read A κ s p x) s)) := by
  have hg (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i in l, ∀ t ∈ Icc a b,
        ‖(F i).U κ s t - A.U κ s t‖ +
          ‖deriv ((F i).U κ s) t - deriv (A.U κ s) t‖ < ε :=
    (A.uniform_graph κ F h ε he).mono fun _ hi => hi s (Ioo_subset_Icc_self hs)
  have hu := moving (F:=fun i => (F i).U κ s) hs (A.U_continuous κ s).continuousAt
    (fun ε he => (hg ε he).mono fun _ hi t ht =>
      lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg _)) (hi t ht))
  have hd : Continuous (deriv (A.U κ s)) := by
    rw [show deriv (A.U κ s) = fun t => A.generator κ t * A.U κ s t from
      funext (A.derivative κ s)]
    exact (A.generator_continuous κ).mul (A.U_continuous κ s)
  have hv := moving (F:=fun i => deriv ((F i).U κ s)) hs hd.continuousAt
    (fun ε he => (hg ε he).mono fun _ hi t ht =>
      lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg _)) (hi t ht))
  let J : (E →L[ℂ] E) →L[ℂ] ℂ := (innerSL ℂ p).comp (ContinuousLinearMap.apply ℂ E x)
  have hp := tendsto_const_nhds (x:=(2:ℝ)) |>.mul
    (((J.continuous.tendsto _).comp hu).inner (𝕜:=ℝ) ((J.continuous.tendsto _).comp hv))
  simp only [(read_derivative _ _ _ _ _ _).deriv]
  exact hp

#print axioms derivative_limit

end ADM.Quantum.TorusRead
