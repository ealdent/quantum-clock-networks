import TorusMovingFlowPropagation
import TorusChargeCost
import TorusNoether

/-! # Which localized launches obey the vacuum budget?

The initial weighted occupation budget separates propagation in the product
topology from propagation along a classical solution of the full constraints.
No weighted estimate on the quantum state after launch is used.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Ball Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window Slots slots domain domain_iff compact compactSet mem_compactSet)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε D B L C t E K : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ z v : Input} {γ : ℝ → Input}

open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels Localized Initialized)
variable {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

/-- Positive observation time follows by continuity from strict initial
smallness. The clock range may be shortened to any smaller positive bound. -/
theorem positive_segment (he : 0 < ε) (h : TorusAtlas.Noether.HamiltonOn u γ (Ioo (-ε) ε))
    (hs : ContDiffOn ℝ ∞ γ (Ioo (-ε) ε))
    (hr : ∀ t ∈ Ioo (-ε) ε, (γ t).1 = s+t) (hb : ‖(γ 0).2‖ < a/4) :
    ∃ T > 0, Segment u a T ε γ := by
  have h₀ : (0:ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr he,he⟩
  have hc := (hs.contDiffAt (isOpen_Ioo.mem_nhds h₀)).continuousAt.snd.norm
  obtain ⟨δ,hδ,hu⟩ := Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds (gt_mem_nhds hb))
  have ha : 0 < a := by linarith [norm_nonneg (γ 0).2]
  let T := min a (min (ε/2) (δ/2))
  have hT : 0 < T := lt_min ha (lt_min (half_pos he) (half_pos hδ))
  have hε : T < ε := (min_le_of_right_le (min_le_left _ _)).trans_lt (half_lt_self he)
  have ht : T < δ := (min_le_of_right_le (min_le_right _ _)).trans_lt (half_lt_self hδ)
  refine ⟨T,hT,h,fun _ hy => hs.contDiffAt (isOpen_Ioo.mem_nhds hy),
    hr,hT.le,min_le_left _ _,hε,fun t h₁ => ?_⟩
  exact le_of_lt (hu (show t ∈ Metric.ball (0:ℝ) δ by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]; exact h₁.trans_lt ht))

#print axioms positive_segment

/-- Same preparation for the budget and the evolution. The frame is fixed at
the initial scale, independently of the unknown time of observation. -/
def BudgetLaunch (w : Window u a) (T ε : ℝ) (γ : ℝ → Input)
    (ρ : TorusQuantum.Width) (unit : ℝ) (hu : 0 < unit) (B : ℝ) : Prop :=
  let b := ScaleTT.Frame.instant s unit hu
  ∃ ψ : ℝ → ↥neutral, Localized (label b ρ γ 0) ψ ∧ Packet.Cost.Within ψ B ∧
    ∃ F, OrbitMinimum T (costAt b ρ w (detector u T ε γ)) F ∧
      Propagates T b ρ w F (label b ρ γ) ψ


namespace Segment
variable (q : Segment u a T ε γ)
include q

private theorem budget_reduction (w : Window u a) (hk : 1 ≤ K)
    (hC : ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 → Control u d z K)
    (h9 : ∃ D > 0, ∃ C ≥ 0, BoundNine T D C w (detector u T ε γ))
    (ρ : TorusQuantum.Width) (unit : ℝ) (hu : 0 < unit) (B : ℝ) :
    BudgetLaunch w T ε γ ρ unit hu B ↔
      ∃ ψ : ℝ → ↥neutral, Localized (Packet.Cost.labelAt ρ unit hu (γ 0)) ψ ∧
        Packet.Cost.Within ψ B := by
  unfold Packet.Cost.labelAt
  rw [q.start]
  constructor
  · rintro ⟨ψ,hl,hb,_⟩
    exact ⟨ψ,hl,hb⟩
  · rintro ⟨ψ,hl,hb⟩
    obtain ⟨F,hF,hp⟩ := q.propagation w hk hC h9 (ScaleTT.Frame.instant s unit hu) ρ
    exact ⟨ψ,hl,hb,F,hF,hp ψ hl⟩

/-- The threshold for propagation under an initial linear frequency budget
reads the conserved residual charge, evaluated on any observation slice. -/
theorem launch_threshold (w : Window u a) (hk : 1 ≤ K)
    (hC : ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 → Control u d z K)
    (h9 : ∃ D > 0, ∃ C ≥ 0, BoundNine T D C w (detector u T ε γ))
    (ρ : TorusQuantum.Width) (unit : ℝ) (hu : 0 < unit) (B : ℝ) (ht : |t| ≤ T) :
    BudgetLaunch w T ε γ ρ unit hu B ↔
      Packet.Cost.freeAt (γ 0) + Packet.Cost.size (u.charge (γ t)) ≤ B := by
  have h₀ := q.in_time q.zero
  rw [q.budget_reduction w hk hC h9,
    Packet.Cost.instant_threshold u ρ unit hu (q.solution 0 h₀).1,
    q.solution.conserved isOpen_Ioo isPreconnected_Ioo (q.in_time ht) h₀]

/-- The full Einstein vacuum constraints on an arbitrary slice are equivalent
to admitting a localized propagating packet with no excess launch budget. -/
theorem launch_vacuum_iff (w : Window u a) (hk : 1 ≤ K)
    (hC : ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 → Control u d z K)
    (h9 : ∃ D > 0, ∃ C ≥ 0, BoundNine T D C w (detector u T ε γ))
    (ρ : TorusQuantum.Width) (unit : ℝ) (hu : 0 < unit) (ht : |t| ≤ T) :
    LatticeExact.Vacuum c (u.z (γ t)) (u.W (γ t)) ↔
      BudgetLaunch w T ε γ ρ unit hu (Packet.Cost.freeAt (γ 0)) := by
  have h₀ := q.in_time q.zero
  rw [q.budget_reduction w hk hC h9,
    ← Packet.Cost.instant_vacuum_iff u ρ unit hu (q.solution 0 h₀).1,
    u.vacuum_iff (q.solution t (q.in_time ht)).1,u.vacuum_iff (q.solution 0 h₀).1,
    q.solution.conserved isOpen_Ioo isPreconnected_Ioo (q.in_time ht) h₀]

/-- The converse uses only the initial localization and its budget. The
classical Hamiltonian path then satisfies the spacetime Einstein equation
throughout its open lifetime, in every normalized atlas gauge. -/
theorem einstein_of_budget (b : TorusAtlas.Gauge u) (unit : ℝ) (hu : 0 < unit)
    (hp : Localized (label (ScaleTT.Frame.instant s unit hu) ρ γ 0) ψ)
    (hw : Packet.Cost.Within ψ (Packet.Cost.freeAt (γ 0))) (ht : t ∈ Ioo (-ε) ε)
    (x : TorusSpace.Point) (v w : TorusAtlas.Homogeneous.Tangent) :
    TorusAtlas.Spacetime.Geometry.ricci b γ t x v w =
      3*c^2/16 * TorusAtlas.Homogeneous.line b (γ t) x v w := by
  have h₀ := q.in_time q.zero
  have hd := (q.solution 0 h₀).1
  have hv := (Packet.Cost.instant_vacuum_iff u ρ unit hu hd).mpr
    ⟨ψ,by unfold Packet.Cost.labelAt; rw [q.start]; exact hp,hw⟩
  exact q.solution.einstein b isOpen_Ioo isPreconnected_Ioo
    (fun r hr => (q.smooth r hr).contDiffWithinAt) (subset_closure h₀) hd
    (q.smooth 0 h₀).continuousAt.continuousWithinAt hv ht x v w

#print axioms einstein_of_budget
#print axioms launch_threshold
#print axioms launch_vacuum_iff

end Segment
end ADM.Quantum.Motion.Moving
