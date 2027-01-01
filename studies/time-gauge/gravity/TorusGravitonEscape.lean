import TorusGravitonEscapeDistance

/-! # Occupation mass escapes without a limiting probability distribution on Fock occupations -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Escape
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc End neutral vacuum Space)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 700000
variable {i j : Site} {N M n m : ℕ} {x : ↥neutral} {z : ℂ} {μ : AllOcc}
  {s c a h t δ ε b : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

theorem coordinate_bound (x : ↥neutral) (μ : AllOcc) :
    ‖x.val μ‖ ≤ ‖project (bounded μ.card) x‖ := by
  have h := lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0)
    (project (bounded μ.card) x).val μ
  rw [project_apply,if_pos (show μ ∈ bounded μ.card from Nat.le_refl _),Submodule.norm_coe] at h
  exact h

theorem coordinate_zero {ι : Type*} {l : Filter ι} {H T : ι → ℝ} {Z : ι → ℂ}
    (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (hH : Tendsto H l (𝓝[>] 0)) (hd : 0 < δ)
    (ht : ∀ᶠ r in l, δ ≤ |T r| ∧ |T r| ≤ a ∧ ‖Z r‖ = 1) (μ : AllOcc) :
    Tendsto (fun r => ‖(Z r • state β ρ w (H r) (T r)).val μ‖ ^ 2) l (𝓝 0) := by
  have h : Tendsto (fun r => (Z r • state β ρ w (H r) (T r)).val μ) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [ht,hH.eventually (finite_particles w ρ hm μ.card hd hε)]
      with r hr hh
    rw [dist_zero_right]
    exact (coordinate_bound _ μ).trans_lt (hh _ hr.1 hr.2.1 _ hr.2.2)
  simpa using h.norm.pow 2

/-- A countably additive normalized occupation law cannot realize the entrywise limit. -/
theorem no_probability_limit {ι : Type*} {l : Filter ι} [l.NeBot] {H T : ι → ℝ} {Z : ι → ℂ}
    (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (hH : Tendsto H l (𝓝[>] 0)) (hd : 0 < δ)
    (ht : ∀ᶠ r in l, δ ≤ |T r| ∧ |T r| ≤ a ∧ ‖Z r‖ = 1)
    {p : AllOcc → ℝ} (hp : HasSum p 1) :
    ¬ ∀ μ : AllOcc, Tendsto (fun r => ‖(Z r • state β ρ w (H r) (T r)).val μ‖ ^ 2)
      l (𝓝 (p μ)) := by
  intro he
  have hzero : p = 0 := funext fun μ =>
    tendsto_nhds_unique (he μ) (coordinate_zero w ρ hm hH hd ht μ)
  rw [hzero] at hp
  exact one_ne_zero (hp.unique hasSum_zero)

#print axioms escape
#print axioms finite_sites
#print axioms finite_particles
#print axioms weak_zero
#print axioms compact_zero
#print axioms no_strong_limit
#print axioms coordinate_zero
#print axioms no_probability_limit

end ADM.Quantum.Osgood.Pair.Escape
