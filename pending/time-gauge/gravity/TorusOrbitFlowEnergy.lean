import TorusOrbitFlowChart

/-! # Measuring the actual reduced Einstein energy on the propagated packet -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open AntiWick.Infinite
open TorusAtlas.Clip (energy energy_eq energy_limit)
open AntiWick.Infinite.Packet.Chart (quantumFrame)
variable {x p : ℝ → Coord}

/-- Both times are uniform. The operator is frozen at r and the state evolves
to s+t. No spatial cutoff occurs in either the state or this operator. -/
theorem Propagates.energy_window (h : Propagates T β ρ w F (labels β ρ x p) ψ)
    (q : ChartTrack T β ρ w F x p) :
    ∀ ε > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (hh : 0 < h) (r : ℝ), |r-s| ≤ a → ∀ t, |t| ≤ T →
      ‖energy (quantumFrame β hh) ρ w r (packetState β ρ w ψ h t) -
        (u.H (r,x t,p t) : ℂ) • packetState β ρ w ψ h t‖ < ε := by
  intro ε hε
  have hq : 0 < ε/3 := by positivity
  obtain ⟨δ,hd,hD⟩ := Packet.Chart.energy_modulus ρ w hq
  obtain ⟨η,he,hE⟩ := w.modulus hq
  obtain ⟨A,hA,hAf,hcov⟩ := (isCompact_closedBall s a).finite_cover_balls (lt_min hd he)
  have hall : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ r ∈ A, ∀ (hh : 0 < h) (t : ℝ), |t| ≤ T →
      ‖energy (quantumFrame β hh) ρ w r (packetState β ρ w ψ h t) -
        (u.H (r,x t,p t) : ℂ) • packetState β ρ w ψ h t‖ < ε/3 := by
    refine (eventually_all_finite hAf).mpr fun r hr => ?_
    have hr' : |r-s| ≤ a := (Real.dist_eq _ _).symm.trans_le (Metric.mem_closedBall.mp (hA hr))
    let B : Detector := ⟨⟨TorusAtlas.Clip.symbol β ρ w 1 r,
      TorusAtlas.Clip.symbol_measurable β ρ w hr' 1,w.major,
      TorusAtlas.Clip.global_bound β ρ w hr' 1⟩,
      TorusAtlas.Clip.invariant (Packet.Chart.unitFrame β) ρ w hr'⟩
    have hf := h.2.2.2.1 B (Packet.Chart.unit_continuous β ρ w hr')
    filter_upwards [hf _ hq] with h hj hh t ht
    specialize hj t ht
    have ec : B.value (labels β ρ x p t) = u.H (r,x t,p t) :=
      Packet.Chart.classical β ρ w (q.smallQ t ht) (q.smallP t ht) _
    rw [ec] at hj
    rw [energy_eq _ _ _ hr',Packet.Chart.scaled_op β ρ w hh hr']
    exact (le_abs_self _).trans_lt hj
  filter_upwards [hall] with l hl hh r hr t ht
  have hr' : r ∈ Metric.closedBall s a := Metric.mem_closedBall.mpr
    (by rw [Real.dist_eq]; exact hr)
  obtain ⟨k,hk,hkr⟩ := Set.mem_iUnion₂.mp (hcov hr')
  have hk' : |k-s| ≤ a := (Real.dist_eq _ _).symm.trans_le (Metric.mem_closedBall.mp (hA hk))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (Metric.mem_ball.mp hkr)
  let v := packetState β ρ w ψ l t
  have hu : ‖v‖ = 1 := h.1 l hh t
  have hb := hD r k hr hk' h1 (quantumFrame β hh)
  have hA' := ContinuousLinearMap.le_of_opNorm_le _ hb v
  rw [hu,mul_one,ContinuousLinearMap.sub_apply] at hA'
  have he' := hE r k hr hk' h2 (x t) (p t)
    (by linarith [w.pos,q.smallQ t ht]) (by linarith [w.pos,q.smallP t ht])
  have hB' : ‖(u.H (k,x t,p t) : ℂ) • v - (u.H (r,x t,p t) : ℂ) • v‖ < ε/3 := by
    rw [norm_sub_rev,← sub_smul,norm_smul,hu,mul_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact he'
  have hC' := hl k hk hh t ht
  have ht4 := dist_triangle4 (energy (quantumFrame β hh) ρ w r v)
    (energy (quantumFrame β hh) ρ w k v) ((u.H (k,x t,p t) : ℂ) • v)
    ((u.H (r,x t,p t) : ℂ) • v)
  simp only [dist_eq_norm] at ht4
  refine ht4.trans_lt ?_
  linarith only [hA',hB',hC']

/-- In particular the instantaneous Hamiltonian has the classical value
in Hilbert norm along the reference curve. -/
theorem Propagates.energy_now (h : Propagates T β ρ w F (labels β ρ x p) ψ)
    (q : ChartTrack T β ρ w F x p) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      ‖energy (atPlanck β h) ρ w (s+t) (packetState β ρ w ψ h t) -
       (u.H (s+t,x t,p t):ℂ) • packetState β ρ w ψ h t‖) := by
  intro ε hε
  filter_upwards [h.energy_window q ε hε,self_mem_nhdsWithin] with l hl hh t ht
  rw [atPlanck_pos β (show 0 < l from hh),abs_of_nonneg (norm_nonneg _)]
  exact hl hh (s+t) (by simpa using ht.trans q.interval) t ht

#print axioms Propagates.energy_window
#print axioms Propagates.energy_now
end ADM.Quantum.Osgood
