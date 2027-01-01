import TorusOrbitFlowSlope

/-! # Hamilton's equation on every bounded smooth invariant cylindrical test -/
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
open LatticeCharge (Site)
open TorusQuantum (Mode)
open TorusAtlas.Clip (time time_mem rawQ_cont rawP_cont check_cont)
variable {R : Finset Site} {B : Detector} {H : Probe (Mode R)} {frame : ScaleTT.Frame}


/-- No derivative of α is assumed. The actual quantum commutator controls
the derivative of this scalar limit, uniformly in the clock reading. -/
theorem Comparison.hamilton (p : Comparison T D C β ρ w F G)
    (q : Track T F α) (hp : Localized (α 0) ψ)
    (hg : BddTwo H) (hl : B.Lifts (embed R) H)
    {t : ℝ} (ht : |t| < T) :
    HasDerivAt (fun r => B.value (α r))
      (fullBracket (unitFrame β) ρ w t hg (α t)) t := by
  have hv := p.average_limit q hp (U:=fun _ => B)
    ((hl.continuous hg).comp continuous_snd) (fun _ => B.bounded)
  have hr := p.quantumRate_limit q hp hg hl
  have hd : TendstoUniformlyOn (quantumRate β ρ w ψ B)
      (fun r => fullBracket (unitFrame β) ρ w r hg (α r)) (𝓝[>] 0)
      (Ioo (-T) T) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [hr ε hε] with h hh r he
    rw [dist_comm,Real.dist_eq]
    exact hh r (abs_lt.mpr he).le
  refine hasDerivAt_of_tendstoLocallyUniformlyOn
    (f:=average β ρ w ψ (fun _ => B)) isOpen_Ioo hd.tendstoLocallyUniformlyOn ?_ ?_
    (abs_lt.mp ht)
  · filter_upwards [self_mem_nhdsWithin] with h hh r _
    exact average_derivative β ρ w ψ B (hp.unit h hh).le r
  · intro r h'
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [hv ε he] with h hh
    rw [Real.dist_eq]
    exact hh r (abs_lt.mpr h').le

/-- Vacuum data supply the necessary packets automatically. -/
theorem ChartTrack.hamilton {x p : ℝ → Coord} (q : ChartTrack T β ρ w F x p)
    (e : Comparison T D C β ρ w F G)
    (hv : LatticeExact.Vacuum c (u.z (s,x 0,p 0)) (u.W (s,x 0,p 0)))
    (hg : BddTwo H) (hl : B.Lifts (embed R) H)
    {t : ℝ} (ht : |t| < T) :
    HasDerivAt (fun r => B.value (labels β ρ x p r))
      (fullBracket (unitFrame β) ρ w t hg (labels β ρ x p t)) t := by
  obtain ⟨_,hψ⟩ := Packet.Chart.prepare β ρ u q.center hv
  exact e.hamilton (q.track e) hψ.localized hg hl ht

#print axioms Comparison.hamilton
#print axioms ChartTrack.hamilton
end ADM.Quantum.Osgood
