import TorusPacketEnergy

/-! # Uniform initial Hamiltonian measurements across the entire clock window -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


namespace Chart
open TorusAtlas (Coord Atlas Ball)
open TorusAtlas.Clip
variable {s c a : ℝ} {u : Atlas s c} {x p : Coord} {ψ : ℝ → ↥neutral}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : Window u a)

theorem uniform (hx : ‖x‖ ≤ a/4) (hp : ‖p‖ ≤ a/4)
    (hl : Localized (canonical b ρ x p) ψ) :
    ∀ ε > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (hh : 0 < h) (r : ℝ), |r-s| ≤ a →
      ‖energy (quantumFrame b hh) ρ ha r (ψ h) - (u.H (r,x,p) : ℂ) • ψ h‖ < ε := by
  intro ε hε
  have hq : 0 < ε/3 := by positivity
  obtain ⟨δ,hd,hD⟩ := energy_modulus ρ ha hq
  obtain ⟨η,he,hE⟩ := ha.modulus hq
  obtain ⟨A,hA,hAf,hcov⟩ := (isCompact_closedBall s a).finite_cover_balls (lt_min hd he)
  have hall : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t ∈ A, ∀ hh : 0 < h,
      ‖energy (quantumFrame b hh) ρ ha t (ψ h) - (u.H (t,x,p) : ℂ) • ψ h‖ < ε/3 := by
    refine (eventually_all_finite hAf).mpr fun t ht => reading b ρ ha hx hp hl ?_ _ hq
    exact (Real.dist_eq _ _).symm.trans_le (Metric.mem_closedBall.mp (hA ht))
  filter_upwards [hall] with h hh'
  intro hh r hr
  have hr' : r ∈ Metric.closedBall s a := Metric.mem_closedBall.mpr
    (by rw [Real.dist_eq]; exact hr)
  obtain ⟨t,ht,htr⟩ := Set.mem_iUnion₂.mp (hcov hr')
  have ht' : |t-s| ≤ a := (Real.dist_eq _ _).symm.trans_le (Metric.mem_closedBall.mp (hA ht))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (Metric.mem_ball.mp htr)
  have hb := hD r t hr ht' h1 (quantumFrame b hh)
  have hu := hl.unit h hh
  have hA' := ContinuousLinearMap.le_of_opNorm_le _ hb (ψ h)
  rw [hu,mul_one,ContinuousLinearMap.sub_apply] at hA'
  have he' := hE r t hr ht' h2 x p (by linarith [ha.pos]) (by linarith [ha.pos])
  have hB' : ‖(u.H (t,x,p) : ℂ) • ψ h - (u.H (r,x,p) : ℂ) • ψ h‖ < ε/3 := by
    rw [norm_sub_rev,← sub_smul,norm_smul,hu,mul_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact he'
  have hC' := hh' t ht hh
  have ht4 := dist_triangle4 (energy (quantumFrame b hh) ρ ha r (ψ h))
    (energy (quantumFrame b hh) ρ ha t (ψ h)) ((u.H (t,x,p) : ℂ) • ψ h)
    ((u.H (r,x,p) : ℂ) • ψ h)
  simp only [dist_eq_norm] at ht4
  refine ht4.trans_lt ?_
  linarith only [hA',hB',hC']

theorem uniform_cutoffs (hx : ‖x‖ ≤ a/4) (hp : ‖p‖ ≤ a/4)
    (hl : Localized (canonical b ρ x p) ψ) :
    ∀ ε > 0, ∀ᶠ a' : ℝ × Finset Site in 𝓝[>] 0 ×ˢ atTop, ∀ (hh : 0 < a'.1) (r : ℝ),
      |r-s| ≤ a → ‖TorusAtlas.Clip.finite (quantumFrame b hh) ρ ha a'.2 r (ψ a'.1) -
        (u.H (r,x,p) : ℂ) • ψ a'.1‖ < ε := by
  intro ε hε
  filter_upwards [(uniform b ρ ha hx hp hl _ (half_pos hε)).prod_mk
    (energy_limit ha _ (half_pos hε))] with a' he
  intro hh r hr
  have hu := hl.unit _ hh
  have hA := ContinuousLinearMap.le_of_opNorm_le _
    (he.2 (quantumFrame b hh) ρ r).le (ψ a'.1)
  rw [hu,mul_one,ContinuousLinearMap.sub_apply] at hA
  refine (norm_sub_le_norm_sub_add_norm_sub _ (energy (quantumFrame b hh) ρ ha r (ψ a'.1))
    _).trans_lt ?_
  exact (add_lt_add_of_le_of_lt hA (he.1 hh r hr)).trans_eq (add_halves ε)

#print axioms uniform
#print axioms uniform_cutoffs
end Chart

end ADM.Quantum.AntiWick.Infinite.Packet
