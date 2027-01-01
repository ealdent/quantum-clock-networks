import TorusMixTriangle

/-! # Compatible initial data with incompatible trajectories -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Mix
open TorusSpace Filter Set
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

open ScaleTT (waveRay₁ waveRay₂ waveRay₃ waveSites waveSum rayCosine)
open EinsteinVertex (wave₁ wave₂ wave₃ k₁ k₂ k₃ A₁ A₂ A₃)
open LatticeTT (TT tensor freq)
open LatticeShear (bending)
open LatticeCharge (idx)
open LatticeLift
open Response (Evolution window)

variable {S T : Finset Site} {s r c : ℝ} {n : ℕ}

variable {s' : ℝ} (u : Chart S s c) (v : Chart T s' c) (h : S ⊆ T)
    (hu : Inside s u.t ((r,0,0) : Input S)) (hv : Inside s' v.t ((r,0,0) : Input T))

/-- Two solutions launched from identical ADM data, with zero translation
charges, exist on a common small interval. The elapsed time is log scale. -/
structure Experiment (p : Coord S) (ε : ℝ) (γ : ℝ → ℝ → Input S)
    (η : ℝ → ℝ → Input T) (r a : ℝ) : Prop where
  small : Evolution u (initial r p a) ε (γ a)
  large : Evolution v (includeData h (initial r p a)) ε (η a)
  same : u.z (γ a 0) = v.z (η a 0) ∧ u.W (γ a 0) = v.W (η a 0)
  energy : u.H (γ a 0) = v.H (η a 0)
  exact : ∀ t ∈ window ε, (γ a t).1 = r+t ∧ (η a t).1 = r+t ∧
    LatticeExact.Vacuum c (u.z (γ a t)) (u.W (γ a t)) ∧
    LatticeExact.Vacuum c (v.z (η a t)) (v.W (η a t))

private theorem restrict_time {d : Input S} {ε δ : ℝ} {f : ℝ → Input S}
    (he : Evolution u d ε f) (hd : 0 < δ) (hl : δ ≤ ε) : Evolution u d δ f := by
  have hs : window δ ⊆ window ε := Ioo_subset_Ioo (neg_le_neg hl) hl
  exact ⟨hd,he.initial,fun t ht => he.ode t (hs ht),fun t ht => he.inside t (hs ht)⟩

include hu hv in
theorem experiment (p : Coord S) :
    ∃ (ε : ℝ) (_ : 0 < ε) (γ : ℝ → ℝ → Input S) (η : ℝ → ℝ → Input T),
      ∀ᶠ a in 𝓝 0, Experiment u v h p ε γ η r a := by
  obtain ⟨ε,hε,F,hF⟩ := Response.local_family u hu
  obtain ⟨δ,hδ,G,hG⟩ := Response.local_family v hv
  have ht : Tendsto (fun a => includeData h (initial r p a)) (𝓝 0) (𝓝 (r,0,0)) := by
    simpa only [include_origin] using ((includeData h).continuous.tendsto _).comp (init_limit r p)
  have hd := lt_min hε hδ
  refine ⟨min ε δ,hd,fun a => F (initial r p a),fun a => G (includeData h (initial r p a)),?_⟩
  filter_upwards [(init_limit r p).eventually hF,ht.eventually hG,
    (init_limit r p).eventually hu.nhds,ht.eventually hv.nhds] with a ha hb ha' hb'
  have e := restrict_time u ha hd (min_le_left _ _)
  have f := restrict_time v hb hd (min_le_right _ _)
  refine ⟨e,f,?_,?_,?_⟩
  · rw [e.initial,f.initial]
    exact data_agree u v h ha' hb'
  · rw [e.initial,f.initial]
    exact energy_agrees u v h ha' hb'
  intro t ht
  have hf : moment (includeData h (initial r p a)) = 0 := by
    rw [initial,include_apply,map_zero,map_smul]
    exact neutral r (up h p) a
  exact ⟨e.time ht,f.time ht,e.vacuum (neutral r p a) ht,f.vacuum hf ht⟩

variable (hn : 0 < n) (hs : pairSites n hn ⊆ S) (ht : waveSites n hn ⊆ T) (hm : Omits S n hn)

include hu hv ht hm in
theorem launched :
    ∃ (ε : ℝ) (_ : 0 < ε) (γ : ℝ → ℝ → Input S) (η : ℝ → ℝ → Input T),
      (∀ᶠ a in 𝓝 0, Experiment u v h (sources hn hs) ε γ η r a) ∧
      Tendsto (fun a => deriv (fun t => reading v (detector n) (η a t)) 0 / a^2)
        (𝓝[≠] 0) (𝓝 (-4/c * Real.exp (-(5*r)))) ∧
      (∀ᶠ a in 𝓝[≠] (0:ℝ), ∀ᶠ t in 𝓝[≠] (0:ℝ),
        t ∈ window ε ∧ ∀ z : Point, v.P (η a t) ≠ LatticeChart.shifted z (u.P (γ a t))) := by
  obtain ⟨ε,hε,γ,η,he⟩ := experiment u v h hu hv (sources hn hs)
  have hf := he.mono fun _ he' => he'.large
  refine ⟨ε,hε,γ,η,he,third_reading hn hs ht h v hv hm hf,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hf,leaves_cutoff hn hs ht h v hv hm]
    with a ha hb
  filter_upwards [(hb.2 ε (η a) ha).2] with t he'
  exact ⟨he'.1,he'.2 S hm s u (γ a t)⟩

#print axioms experiment
#print axioms launched
end ADM.Quantum.TorusModuli.Mix
