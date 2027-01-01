import TorusOrbitFlowGradient

/-! # The exact derivative of an evolving expectation and its classical error -/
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


def quantumRate (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ψ : ℝ → ↥neutral) (B : Detector) (h t : ℝ) :=
  let b := atPlanck β h
  expect (bracket b.hbar (clockK b ρ w t).act (B.dilate b.unit).act)
    (packetState β ρ w ψ h t)

theorem average_derivative (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ψ : ℝ → ↥neutral) (B : Detector) {h : ℝ} (hn : ‖ψ h‖ ≤ 1) (t : ℝ) :
    HasDerivAt (average β ρ w ψ (fun _ => B) h) (quantumRate β ρ w ψ B h t) t := by
  let b := atPlanck β h
  let path := (clock_regular b ρ w).path
  let Y := (B.dilate b.unit).act
  have e : evolved path b.hbar (ψ h) = packetState β ρ w ψ h := funext fun k =>
    congrArg (fun A : ↥neutral ≃ₗᵢ[ℂ] ↥neutral => A (ψ h))
      (clock_flow b ρ w (clock_regular b ρ w) k)
  have hs := evolved_solves (T:=|t|) path b.hbar_pos hn
  rw [e] at hs
  have hr := heisenberg (R:=0) (B:=fun _ => Y) (hs.symmetric t le_rfl)
    (hs.evolution t le_rfl) (fun _ => hasDerivAt_const _ _)
    (Eventually.of_forall fun _ => le_rfl)
  rw [zero_add] at hr
  exact hr

theorem physical_bracket (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (hg : BddTwo H) (hl : B.Lifts (embed R) H) :
    ∃ M : ℝ, ∀ (b : ScaleTT.Frame), b.width = β.width → ∀ t : ℝ,
      ‖bracket b.hbar (clockK b ρ w t).act (B.dilate b.unit).act -
        ((classicalRate β ρ w hg hl t).dilate b.unit).act‖ ≤ M*b.hbar := by
  obtain ⟨j,_,hj⟩ := clock_commutator β ρ w R
  obtain ⟨A,hA⟩ := hg.cap
  let k := jetRate (Mode R) (A*1+A*1*1)
  refine ⟨j*k,fun b hb t => ?_⟩
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have he := hj b hb t k hk (hg.dilate b.positive.le) (hl.dilate b.unit)
    (profile_cost hA b.positive.le)
  have eq : (clockBracket b ρ w t (hg.dilate b.positive.le) (hl.dilate b.unit)).act =
      ((classicalRate β ρ w hg hl t).dilate b.unit).act := by
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    apply Detector.distance
    intro z
    change |fullBracket b ρ w t (hg.dilate b.positive.le) z -
      fullBracket (unitFrame β) ρ w t hg (b.unit • z)| ≤ 0
    rw [bracket_units hb ρ w t hg z,sub_self,abs_zero]
  rwa [eq] at he

theorem Comparison.quantumRate_limit (p : Comparison T D C β ρ w F G)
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

#print axioms average_derivative
#print axioms physical_bracket
#print axioms Comparison.quantumRate_limit
end ADM.Quantum.Osgood
