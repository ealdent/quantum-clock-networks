import TorusFluctReadJet

/-! # A uniform approximation of values and derivatives on the entire protected interval -/
noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter Set
open scoped Topology Uniformity ComplexConjugate
set_option maxHeartbeats 500000
variable {a T h t s ε δ : ℝ} {R : Family}

theorem Approx.jet_uniform (H : Approx a T R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T →
      dist (readJet (solution a) t) (readJet (R h) t) < ε := by
  have hδ := half_pos hε
  filter_upwards [H.uniform 0 0 _ hδ,H.uniform 0 1 _ hδ,
    H.uniform_deriv 0 0 _ hδ,H.uniform_deriv 0 1 _ hδ] with h h₁ h₂ h₃ h₄
  intro t ht
  obtain ⟨z,hz,hz'⟩ := h₃ t ht
  obtain ⟨y,hy,hy'⟩ := h₄ t ht
  rw [dist_comm,readJet,readJet,Prod.dist_eq]
  simp only [entries,Prod.dist_eq,Real.dist_eq,← Complex.sub_re,← Complex.sub_im,hz.deriv,hy.deriv]
  exact max_lt
    (max_lt ((Complex.abs_re_le_norm _).trans_lt ((h₁ t ht).trans_lt (half_lt_self hε)))
      ((Complex.abs_im_le_norm _).trans_lt ((h₂ t ht).trans_lt (half_lt_self hε))))
    (max_lt ((Complex.abs_re_le_norm _).trans_lt (hz'.trans_lt (half_lt_self hε)))
      ((Complex.abs_im_le_norm _).trans_lt (hy'.trans_lt (half_lt_self hε))))

theorem Approx.pair_uniform (H : Approx a T R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T →
      dist (entries (solution a) t) (readPair R h t) < ε := by
  filter_upwards [H.jet_uniform ε hε] with h hh t ht
  specialize hh t ht
  rw [Prod.dist_eq,max_lt_iff] at hh
  exact hh.1

theorem jet_modulus (a T : ℝ) (f : EntryJet → ℝ)
    (hf : ∀ t : ℝ, ContinuousAt f (readJet (solution a) t)) (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, |t| ≤ T → ∀ p : EntryJet, dist (readJet (solution a) t) p < δ →
      |f p - f (readJet (solution a) t)| < ε := by
  have hc := (isCompact_Icc (a:= -T) (b:=T)).image (jet_continuous a)
  have hu := hc.uniformContinuousAt_of_continuousAt f
    (by rintro _ ⟨t,_,rfl⟩; exact hf t) (Metric.uniformity_basis_dist.mem_of_mem hε)
  obtain ⟨δ,hδ,h⟩ := Metric.mem_uniformity_dist.mp hu
  refine ⟨δ,hδ,fun t ht p hp => ?_⟩
  rw [abs_sub_comm,← Real.dist_eq]
  exact h hp (mem_image_of_mem _ (abs_le.mp ht))

theorem Approx.jet_comp (H : Approx a T R) (f : EntryJet → ℝ)
    (hf : ∀ t : ℝ, ContinuousAt f (readJet (solution a) t)) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T →
      |f (readJet (R h) t) - f (readJet (solution a) t)| < ε := by
  obtain ⟨δ,hδ,m⟩ := jet_modulus a T f hf hε
  filter_upwards [H.jet_uniform δ hδ] with h hh t ht
  exact m t ht _ (hh t ht)

theorem Approx.signal_uniform (H : Approx a T R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T →
      |signal R h t - elapsed a t| < ε := by
  have hh := H.jet_comp (fun p => recover p.1)
    (fun t => (recover_continuous (show 0 < (readJet (solution a) t).1.1 from solution_re_pos a t)).comp continuousAt_fst) hε
  filter_upwards [hh] with h hu t ht
  rw [← recover_solution a t]
  exact hu t ht

#print axioms Approx.jet_uniform
#print axioms Approx.pair_uniform
#print axioms Approx.signal_uniform

end ADM.Quantum.Osgood.Fluct
