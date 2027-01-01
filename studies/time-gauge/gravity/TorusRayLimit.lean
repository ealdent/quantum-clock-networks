import TorusRayLimitSection

/-! # Saturated profiles determine any scalar phase of the exact clipped evolution -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open TorusSpace Filter Set
open LatticeCharge (Site)
open TorusQuantum (Mode)
open AntiWick.Infinite (embed AllMode neutral physical)
open AntiWick.Infinite.Ray (packet packet_unit packet_limit uniform_residual scalar_phase)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c a : ℝ} {u : Atlas s c} {r t : ℝ}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : Window u a)

/-- Approximation is uniform in the entire time interval. First select the
section by operator and symbol error, then its packet by the finite limit. -/
theorem profile_residual (hc : ∀ v ∈ Icc r t, |v-s| ≤ a)
    (F : ℝ → State) (hm : ∀ v ∈ Icc r t, F v ∈ domain s a)
    (hf : ContinuousOn (fun v => weaken (F v)) (Icc r t))
    (z : Labels) (hz : ∀ i, ‖z i‖ = 1)
    (hs : ∀ v : ℝ, |v-s| ≤ a → Tendsto
      (fun w : ℝ × Labels => weaken (data b ρ ha.pos b.unit v (w.1 • w.2)))
      (atTop ×ˢ 𝓝 z) (𝓝 (weaken (F v)))) :
    ∀ ε : ℝ, 0 < ε → ∃ x : ↥neutral, ‖x‖ = 1 ∧ ∀ v ∈ Icc r t,
      ‖(continuum b ρ ha).H v x - (u.H (F v) : ℂ) • x‖ ≤ ε := by
  intro ε he
  have hε : 0 < ε/3 := by positivity
  obtain ⟨S,hS,hD⟩ := ((energy_limit ha (ε/3) hε).and
    (uniform_sections ha.cont (ε/3) hε)).exists
  obtain ⟨n,hn⟩ := (section_uniform b ρ ha S hc F hm hf z hz hs (ε/3) hε).exists
  let x := packet (z ∘ embed S) n
  have hx : ‖x‖ = 1 := packet_unit _ (fun i => hz (embed S i)) n
  refine ⟨x,hx,?_⟩
  intro v hv
  have h₁ : dist (energy b ρ ha v x) (finite b ρ ha S v x) ≤ ε/3 := by
    rw [dist_comm,dist_eq_norm]
    have ho := (finite b ρ ha S v - energy b ρ ha v).le_opNorm x
    rw [hx,mul_one] at ho
    exact ho.trans (hS b ρ v).le
  have h₂ : dist (finite b ρ ha S v x) ((u.H (cutoff S (F v)) : ℂ) • x) ≤ ε/3 := by
    rw [dist_eq_norm]
    exact hn v hv
  have h₃ : dist ((u.H (cutoff S (F v)) : ℂ) • x) ((u.H (F v) : ℂ) • x) ≤ ε/3 := by
    rw [dist_eq_norm,← sub_smul,norm_smul,hx,mul_one,← Complex.ofReal_sub,Complex.norm_real,
      ← dist_eq_norm]
    exact (hD _ (hm v hv)).le
  rw [← dist_eq_norm]
  exact (dist_triangle4 _ _ _ _).trans
    ((add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring))

/-- Any scalar propagator on the physical sector must have the phase of every
admissible saturated profile. The coupling may be arbitrary. -/
theorem profile_phase (hr : r ≤ t) (hc : ∀ v ∈ Icc r t, |v-s| ≤ a)
    (F : ℝ → State) (hm : ∀ v ∈ Icc r t, F v ∈ domain s a)
    (hf : ContinuousOn (fun v => weaken (F v)) (Icc r t))
    (z : Labels) (hz : ∀ i, ‖z i‖ = 1)
    (hs : ∀ v : ℝ, |v-s| ≤ a → Tendsto
      (fun w : ℝ × Labels => weaken (data b ρ ha.pos b.unit v (w.1 • w.2)))
      (atTop ×ˢ 𝓝 z) (𝓝 (weaken (F v))))
    {κ : ℝ} {«λ₀» : ℂ} (hh : ∀ x, (continuum b ρ ha).U κ r t x = «λ₀» • x) :
    «λ₀» = Complex.exp (-Complex.I * (κ : ℂ) * ((∫ v in r..t, u.H (F v)) : ℂ)) := by
  have hcont : ContinuousOn (fun v => u.H (F v)) (Icc r t) :=
    ha.cont.comp hf (fun v hv => mem_compactSet (hm v hv))
  exact scalar_phase (continuum b ρ ha) κ hr (fun v => u.H (F v)) hcont
    (profile_residual b ρ ha hc F hm hf z hz hs) hh

#print axioms profile_residual
#print axioms profile_phase

end ADM.Quantum.TorusAtlas.Clip.Boundary
