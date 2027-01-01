import TorusMotionFlowTerms

/-! # The pointwise Osgood estimate for the full clipped evolution -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window Slots slots domain domain_iff compact compactSet mem_compactSet)
open TorusAtlas.Homogeneous (Trajectory)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε D B L C t E : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ z v : TorusAtlas.State} {γ : ℝ → TorusAtlas.State}

open TorusAtlas.Clip (domain_bound)

namespace Segment
variable (q : Segment u a T ε γ)
include q

theorem pair_bound (w : Window u a) (b : WaveBounds u a) (m : FlowCaps u a D)
    (ht : |t| ≤ T) (x p : Slots)
    (hu : cost u (world s t w.pos x p) (γ t) ≤ D / exp 1)
    (j : Fin 5) :
    |pairTerm u (world s t w.pos x p) (γ t) a x p j| ≤
      2*m.termConst * Osgood.phi D (cost u (world s t w.pos x p) (γ t)) := by
  let d := world s t w.pos x p
  have hd : d ∈ domain s a :=
    domain_bound w.pos (by simpa using ht.trans q.interval) x p
  have hz := q.in_domain ht
  have hs : d.1 = (γ t).1 := (q.scale ht).symm
  have hc := gap_cap hd hz j
  have hg := b.gap_root hd (γ t) j
  have hj := m.jac_close w (x:=x) (p:=p) (q.small t ht) j hg.1 hg.2
  have hq := m.axis w b hd hz (q.pure ht) hs hu hj (m.jac_abs x p j)
    rfl (shearQ_norm j) rfl (shearP_norm j) hg.1 hc.1
  have hp := m.axis w b hd hz (q.pure ht) hs hu hj (m.jac_abs x p j)
    rfl (shearP_norm j) rfl (shearQ_norm j) hg.2 hc.2
  rw [pairTerm,two_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add hq hp)

theorem nine (w : Window u a) (b : WaveBounds u a) :
    ∃ D > 0, ∃ C ≥ 0, BoundNine T D C w (energy u T ε γ) := by
  obtain ⟨D,hD,hmax⟩ := q.range w
  obtain ⟨m⟩ := flow_caps w b hD
  have hm := m.term_pos w.pos
  have hc := m.Cpos
  refine ⟨D,zero_lt_one.trans_le hD,m.C + 10*m.termConst,by positivity,?_⟩
  intro t ht x p
  let d := world s t w.pos x p
  have hd : d ∈ domain s a :=
    domain_bound w.pos (by simpa using ht.trans q.interval) x p
  have hs : d.1 = s+t := rfl
  have hu := hmax d hd
  rw [q.energy_at ht hs] at hu
  have h₀ := m.slope d hd _ (excess_le_cost _ _ _) hu unitTime rfl
    (by simp [unitTime,Prod.norm_def])
  have h₁ := Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
    q.pair_bound w b m ht x p hu j
  rw [q.transport w hd ht hs x p,q.energy_at ht hs]
  refine (abs_add_le _ _).trans ((add_le_add h₀
    ((Finset.abs_sum_le_sum_abs _ _).trans h₁)).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  unfold d
  ring

#print axioms pair_bound
#print axioms nine
end Segment

end ADM.Quantum.Motion
