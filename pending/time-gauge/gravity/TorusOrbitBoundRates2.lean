import TorusOrbitBoundPhysical
import TorusOrbitFlowCanonical

/-! # Hamilton equations from the propagated quantum expectations -/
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

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

open TorusAtlas (cutoff weaken)
open TorusAtlas.Clip (data time time_mem)
open TorusQuantum (modeIn)
open AntiWick.Infinite (law operator operator_strong operator_distance)
variable {frame : ScaleTT.Frame} {H : Probe (Mode R)} {M : ℝ}

open Bargmann (phase phase_norm)
open AntiWick.Infinite.Packet (turn_continuous turn_compose turn_commute turn_period)


variable {E : ℝ → Labels → ℝ}
open scoped Real

open TorusSpace (Point axis)
open TorusAtlas (State project includeFinite)
open TorusAtlas.Clip (domain compact compactSet distance_zero turned data_mem mem_compactSet)
open TorusQuantum (action)
open TorusModuli (Input)

variable {e : ChartState → ℝ} {K : Set ChartState} {d : ChartState}
open TorusAtlas.Clip (time_eq cutoff_mem)

open TorusAtlas (wave shearUnit tone_apply keep keep_apply cutoff_apply)
open TorusAtlas.Clip (Slots slots slots_injective bound_hom bound_wave rawQ rawP single
  Plane sqLength ProfileReduction factor_smooth sumLabel diffLabel)
open LatticeAtlas (envelope envelope_pos site)
open LatticeCharge (idx)
open AntiWick.Infinite.Packet.Chart (canonical rawQ_canonical rawP_canonical)
open scoped ContDiff

variable {L N : Differential} {i : Site} {J : ℝ}


open TorusAtlas.Smooth (dominated sum_zero)
open TorusAtlas.Clip (uniform_sections)

open TorusAtlas.Clip (small_identity)
open AntiWick.Infinite
variable {x p : ℝ → Coord} {B : Detector}


theorem Barrier.average_limit (p : Barrier T D C β ρ w F)
    (q : Track T F α) (hp : Localized (α 0) ψ)
    (hc : Continuous (fun x : ℝ × Labels => (U x.1).value x.2))
    {M : ℝ} (hb : ∀ t z, |(U t).value z| ≤ M) :
    UniformZero (𝓝[>] 0) T (fun h t => average β ρ w ψ U h t - (U t).value (α t)) := by
  have hi := p.packet_initial q.time hp q.initial
  have hn : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖ψ h‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (hp.unit h hh).le
  have hl := p.readout (q.joint hc hb) q.time (atPlanck_width β) (atPlanck_limit β) hn hi
  intro ε hε
  filter_upwards [hl ε hε,self_mem_nhdsWithin] with h hh he t ht
  specialize hh t ht
  rw [← (clockU (atPlanck β h) ρ w t).norm_map, map_sub, map_smul,
    LinearIsometryEquiv.apply_symm_apply] at hh
  exact (expect_centered _ (packetState_norm (β:=β) (ρ:=ρ) (w:=w) hp he t) _).trans_lt
    ((le_abs_self _).trans_lt hh)

theorem Barrier.quantumRate_limit (p : Barrier T D C β ρ w F)
    (q : Track T F α) (hp : Localized (α 0) ψ)
    (hg : BddTwo H) (hl : B.Lifts (embed R) H) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      quantumRate β ρ w ψ B h t - fullBracket (unitFrame β) ρ w t hg (α t)) := by
  obtain ⟨M,hM⟩ := classicalRate_bound β ρ w hg hl
  have he := p.average_limit q hp (U:=classicalRate β ρ w hg hl)
    (fullBracket_joint (unitFrame β) ρ w hg) hM
  obtain ⟨A,hA⟩ := physical_bracket β ρ w hg hl
  have hh := (atPlanck_limit β).const_mul A
  rw [mul_zero] at hh
  intro ε hε
  have hδ := half_pos hε
  filter_upwards [self_mem_nhdsWithin,he _ hδ,hh.eventually (gt_mem_nhds hδ)] with h hn h₁ h₂ t ht
  have hv := packetState_norm (β:=β) (ρ:=ρ) (w:=w) hp (show 0 < h from hn) t
  have hq := expect_le hv.le (hA _ (atPlanck_width β h) t)
  exact (abs_sub_le _ (average β ρ w ψ (classicalRate β ρ w hg hl) h t) _).trans_lt
    ((add_lt_add (hq.trans_lt h₂) (h₁ t ht)).trans_eq (add_halves ε))

theorem Barrier.hamilton (p : Barrier T D C β ρ w F)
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

#print axioms Barrier.hamilton
end ADM.Quantum.Osgood
