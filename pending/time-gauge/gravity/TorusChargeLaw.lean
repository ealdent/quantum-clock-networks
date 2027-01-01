import TorusChargeLawMotion

/-! # Conservation of the full joint chart momentum law -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.ChargeLaw
open Filter Set TorusSpace Sector
open LatticeCharge (Site)
open TorusAtlas.Clip.Defect
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusAtlas.Clip.Short (Section)
variable {s c a T t t' : ℝ} {u : Atlas s c} {ha : Window u a}
variable {K K' : Set Labels} {ψ φ : ℝ → ↥neutral} {U : ℝ → End}

theorem Carries.algebra_law (hu : Carries U ψ φ)
    (hc : IsCompact K) (hb : Controlled K t) (hp : Supported K ψ)
    (hc' : IsCompact K') (hb' : Controlled K' t') (hp' : Supported K' φ)
    {g : C(I → ℝ, ℝ)} (hg : g ∈ algebra) :
    Tendsto (fun h => (reading t g).eval ψ h - (reading t' g).eval φ h) (𝓝[>] 0) (𝓝 0) := by
  apply parameter_iff.mp
  have h₁ := recovery g (bounded_of_mem hg) hc hb hp
  have h₂ := recovery g (bounded_of_mem hg) hc' hb' hp'
  simpa only [sub_add_sub_cancel,sub_sub_sub_cancel_right,zero_add,sub_zero] using
    (h₁.add (hu.averages hp.unit hg)).sub h₂

theorem close_on_support (hp : Supported K ψ) {f g : C(I → ℝ, ℝ)} {δ ε : ℝ}
    (hf : ∀ q ∈ charge t '' K, |f q - g q| < δ) (he : δ < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), dist ((reading t f).eval ψ h) ((reading t g).eval ψ h) < ε := by
  have upper (F G : Test) (h : ∀ z ∈ K, F.f z - G.f z < δ) :
      ∀ᶠ h in 𝓝[>] (0 : ℝ), F.eval ψ h - G.eval ψ h < ε := by
    have hs : ∀ z ∈ K, (F.deduct G 1).f z ≤ δ :=
      fun z hz => by simpa only [Test.deduct,one_mul] using (h z hz).le
    simpa only [Test.eval_deduct,one_mul] using hp.upper _ _ hs ε he
  have h (z : Labels) (hz : z ∈ K) := abs_lt.mp (hf _ (mem_image_of_mem _ hz))
  filter_upwards [upper (reading t f) (reading t g) (fun z hz => (h z hz).2),
    upper (reading t g) (reading t f) (fun z hz => by
      rw [← neg_sub]
      exact neg_lt.mp (h z hz).1)] with h h₁ h₂
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [h₂],h₁⟩

/-- A single approximant on the union tests both endpoints, including correlations. -/
theorem Carries.law (hu : Carries U ψ φ)
    (hc : IsCompact K) (hb : Controlled K t) (hp : Supported K ψ)
    (hc' : IsCompact K') (hb' : Controlled K' t') (hp' : Supported K' φ)
    (g : C(I → ℝ, ℝ)) :
    Tendsto (fun h => (reading t g).eval ψ h - (reading t' g).eval φ h) (𝓝[>] 0) (𝓝 0) := by
  have hD := (hc.image (continuous_charge t)).union (hc'.image (continuous_charge t'))
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨f,hf,hq⟩ := approximate g hD (show 0 < ε/4 by positivity)
  have hd : ε/4 < ε/3 := by linarith
  have h₁ := close_on_support (t:=t) (f:=f) (g:=g) hp (fun q h => hq q (.inl h)) hd
  have h₂ := close_on_support (t:=t') (f:=f) (g:=g) hp' (fun q h => hq q (.inr h)) hd
  have h₃ := hu.algebra_law hc hb hp hc' hb' hp' hf
  filter_upwards [h₁,h₂,Metric.tendsto_nhds.mp h₃ (ε/3) (by positivity)] with h h₁ h₂ h₃
  rw [dist_zero_right,← dist_eq_norm] at h₃ ⊢
  rw [dist_comm] at h₁
  refine (dist_triangle4 _ ((reading t f).eval ψ h) ((reading t' f).eval φ h) _).trans_lt ?_
  linarith only [h₁,h₂,h₃]

/-- Uniformly bounded physical time, with the frame, widths, section and times
allowed to depend on h. Each endpoint has its own controlled compact support. -/
theorem transport (hm : ∀ᶠ h in 𝓝[>] (0 : ℝ), Moves ha T h (ψ h) (φ h))
    (hc : IsCompact K) (hb : Controlled K t) (hp : Supported K ψ)
    (hc' : IsCompact K') (hb' : Controlled K' t') (hp' : Supported K' φ)
    {g : (I → ℝ) → ℝ} (hg : Continuous g) :
    Tendsto (fun h => husimi (ψ h) h (fun z => g (charge t z)) -
      husimi (φ h) h (fun z => g (charge t' z))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_,hu⟩ := of_moves hm
  exact hu.law hc hb hp hc' hb' hp' ⟨g,hg⟩

/-- The same comparison directly in the neutral Hilbert space. -/
theorem operator_transport (hm : ∀ᶠ h in 𝓝[>] (0 : ℝ), Moves ha T h (ψ h) (φ h))
    (hc : IsCompact K) (hb : Controlled K t) (hp : Supported K ψ)
    (hc' : IsCompact K') (hb' : Controlled K' t') (hp' : Supported K' φ)
    (g : C(I → ℝ, ℝ)) :
    Tendsto (fun h => ⟪ψ h,(reading t g).op h (ψ h)⟫_ℂ -
      ⟪φ h,(reading t' g).op h (φ h)⟫_ℂ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_,hu⟩ := of_moves hm
  have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (hu.law hc hb hp hc' hb' hp' g)
  simpa only [Function.comp_def,Complex.ofReal_sub,Complex.ofReal_zero,reading_expectation] using ht

/-- The clock evolution with any regulator, including the continuum choice. -/
theorem at_time (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : Window u a)
    (J : ℝ → Section) (r v : ℝ)
    (hc : IsCompact K) (hb : Controlled K t) (hp : Supported K ψ)
    (hc' : IsCompact K') (hb' : Controlled K' t')
    (hp' : Supported K' (StateAt b ρ ha J r v ψ))
    {g : (I → ℝ) → ℝ} (hg : Continuous g) :
    Tendsto (fun h => husimi (ψ h) h (fun z => g (charge t z)) -
      husimi (StateAt b ρ ha J r v ψ h) h (fun z => g (charge t' z))) (𝓝[>] 0) (𝓝 0) :=
  transport (path_moves b ρ ha J r v hp.unit) hc hb hp hc' hb' hp' hg

#print axioms Carries.algebra_law
#print axioms close_on_support
#print axioms Carries.law
#print axioms transport
#print axioms operator_transport
#print axioms at_time

end ADM.Quantum.AntiWick.Infinite.Packet.ChargeLaw
