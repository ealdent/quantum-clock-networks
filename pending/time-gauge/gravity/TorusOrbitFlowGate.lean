import TorusOrbitFlowReadout

/-! # One asymptotically norm-one selector for all continuous invariant readouts -/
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


def gate (F : ℝ → Detector) (ε : ℝ → ℝ) (h : ℝ) : End :=
  (((F 0).dilate (Real.sqrt h)).sharp (ε h)).act

/-- One initial localization, selected before choosing an observable.
It is tested against the actual physical unit packet. -/
def Selection (T : ℝ) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (F : ℝ → Detector) (α : ℝ → Labels) (ψ : ℝ → ↥neutral) : Prop :=
  ∃ ε : ℝ → ℝ, (∀ h, 0 < ε h) ∧ Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => ‖gate F ε h (ψ h) - ψ h‖) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => ‖gate F ε h‖) (𝓝[>] 0) (𝓝 1) ∧
    ∀ B : Detector, Continuous B.value →
      UniformZero (𝓝[>] 0) T (fun h t =>
        ‖(pull (atPlanck β h) ρ w t B - (B.value (α t):ℂ) • (1:End)) * gate F ε h‖)

theorem Comparison.select (p : Comparison T D C β ρ w F G)
    (q : Track T F α) (hp : Localized (α 0) ψ) : Selection T β ρ w F α ψ := by
  let J := 𝓝[>] (0:ℝ)
  let H := fun h => (F 0).dilate (atPlanck β h).unit
  have hi := p.packet_initial q.time hp q.initial
  have h₀ := (p.classical 0 (by rw [abs_zero]; exact q.time)).1
  obtain ⟨ε,hε,hs,hq⟩ := shrinking_scale hi (atPlanck_limit β) (fun h => (atPlanck β h).hbar_pos)
  have hn : ∀ h z, 0 ≤ (H h).value z := fun h z => h₀ ((atPlanck β h).unit • z)
  have hv : ∀ᶠ h in J, ‖ψ h‖ = 1 := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact hp.unit h hh
  have hg (h : ℝ) (hh : 0 < h) : gate F ε h = ((H h).sharp (ε h)).act := by
    unfold H
    rw [atPlanck_pos β hh]
    rfl
  refine ⟨ε,hε,hs,?_,?_,fun B hc => ?_⟩
  · have hb := hq.sqrt
    rw [Real.sqrt_zero] at hb
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [hv,self_mem_nhdsWithin] with h hh he
    rw [hg h he]
    have e := Real.sqrt_le_sqrt ((H h).sharp_error (hε h) (hn h) hh.le)
    rwa [Real.sqrt_sq (norm_nonneg _)] at e
  · have e := sharp_full (Eventually.of_forall hε) (Eventually.of_forall hn) hv hq
    refine e.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [hg h hh]
  · have e := p.localized (q.separates.reading q.continuous hc) q.time (atPlanck_width β)
      (atPlanck_limit β) (sharp_window (F 0) hs (Eventually.of_forall fun h => (hε h).le))
    intro r hr
    filter_upwards [self_mem_nhdsWithin,e r hr] with h hh he t ht
    rw [hg h hh]
    exact he t ht

#print axioms Comparison.select
end ADM.Quantum.Osgood
