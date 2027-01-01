import TorusMovingTransport

/-! # A quantum propagation theorem for analytic, spatially varying vacuum geometries -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas Gauge Ball Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window domain Slots mem_compactSet)
open Osgood
open LatticeAtlas (envelope envelope_pos)
open Real (exp sqrt)
variable {s c a T ε D C K V B t : ℝ} {u : Atlas s c}
  {d z : Input} {γ : ℝ → Input}

open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels Localized Initialized)
variable {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

theorem Segment.restrict (q : Segment u a T ε γ) (h₀ : 0 ≤ t) (ht : t ≤ T) :
    Segment u a t ε γ where
  solution := q.solution
  smooth := q.smooth
  scale := q.scale
  time := h₀
  interval := ht.trans q.interval
  margin := ht.trans_lt q.margin
  small _ hr := q.small _ (hr.trans ht)

def Corresponds (w : Window u a) (T ε : ℝ) (γ : ℝ → Input) :=
  ∀ (β : ScaleTT.Frame) (ρ : TorusQuantum.Width),
    ∃ F, OrbitMinimum T (costAt β ρ w (detector u T ε γ)) F ∧
      ∀ ψ : ℝ → ↥neutral, Localized (label β ρ γ 0) ψ →
        Propagates T β ρ w F (label β ρ γ) ψ

theorem Segment.corresponds (q : Segment u a T ε γ) (h : LocalBounds u a K C)
    (hv : Speed u T γ V) : Corresponds h.window T ε γ :=
  q.propagation h.window h.one h.control (q.transport h hv)

theorem Segment.threshold (q : Segment u a T ε γ) (h : LocalBounds u a K C)
    (hv : Speed u T γ V) (ρ : TorusQuantum.Width) (unit : ℝ) (hu : 0 < unit)
    (B : ℝ) (ht : |t| ≤ T) :
    BudgetLaunch h.window T ε γ ρ unit hu B ↔
      Packet.Cost.freeAt (γ 0) + Packet.Cost.size (u.charge (γ t)) ≤ B :=
  q.launch_threshold h.window h.one h.control (q.transport h hv) ρ unit hu B ht

theorem Segment.minimum (q : Segment u a T ε γ) (h : LocalBounds u a K C)
    (hv : Speed u T γ V) (ρ : TorusQuantum.Width) (unit : ℝ) (hu : 0 < unit)
    (ht : |t| ≤ T) :
    BudgetLaunch h.window T ε γ ρ unit hu (Packet.Cost.freeAt (γ 0)) ↔
    LatticeExact.Vacuum c (u.z (γ t)) (u.W (γ t)) :=
  (q.launch_vacuum_iff h.window h.one h.control (q.transport h hv) ρ unit hu ht).symm

/-- The radius is chosen before the path, the frame, and the initial quantum state. -/
theorem correspondence (u : Atlas s c) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ w : Window u a, ∀ (T ε : ℝ) (γ : ℝ → Input),
      Segment u a T ε γ → (∃ V, Speed u T γ V) →
      Corresponds w T ε γ ∧
      (∀ (ρ : TorusQuantum.Width) (unit : ℝ) (hu : 0 < unit)
        (B t : ℝ), |t| ≤ T →
        (BudgetLaunch w T ε γ ρ unit hu B ↔
          Packet.Cost.freeAt (γ 0) + Packet.Cost.size (u.charge (γ t)) ≤ B)) ∧
      (∀ (ρ : TorusQuantum.Width) (unit : ℝ) (hu : 0 < unit)
        (t : ℝ), |t| ≤ T →
        (BudgetLaunch w T ε γ ρ unit hu (Packet.Cost.freeAt (γ 0)) ↔
          LatticeExact.Vacuum c (u.z (γ t)) (u.W (γ t)))) := by
  obtain ⟨K,C,h⟩ := local_bounds u
  filter_upwards [h] with a ha
  refine ⟨ha.window,?_⟩
  rintro T ε γ q ⟨V,hv⟩
  exact ⟨q.corresponds ha hv,fun ρ unit hu B _ ht => q.threshold ha hv ρ unit hu B ht,
    fun ρ unit hu _ ht => q.minimum ha hv ρ unit hu ht⟩

#print axioms Segment.restrict
#print axioms Segment.corresponds
#print axioms Segment.threshold
#print axioms Segment.minimum
#print axioms correspondence

end ADM.Quantum.Motion.Moving
