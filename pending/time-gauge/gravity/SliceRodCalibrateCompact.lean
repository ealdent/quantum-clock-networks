import SliceRodCalibrateMenus
import SliceRodCalibrateMoments

/-! # Uniform two-parameter accuracy on a compact stripe interval -/
noncomputable section
namespace ADM.Slice.Rod.StripeClock

open Quantum TorusSpace Filter Set
open scoped Topology Real ContDiff
open TorusAtlas (Atlas Gauge Ball weaken)
open TorusAtlas.Clip (Labels Window)
open NeutralPoint (Equivariant orbit_eval)
open AntiWick.Infinite (neutral AllMode)
open AntiWick.Infinite.Packet (Initialized Localized)
open Osgood (Detector Propagates packetState UniformZero)
open Osgood.Pair
open Motion.Moving (gain gain_pos gain_cap Segment Corresponds Speed LocalBounds)
open Real (exp)
open TorusAtlas

set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1100000
set_option maxRecDepth 4700

variable {s c a T ε H p : ℝ} {u : Atlas s c}
    {d : TorusAtlas.State} {γ : ℝ → TorusAtlas.State} {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}
variable {us : Atlas s (-4*H)}

open scoped NNReal
variable {Γ : Developments} {C L : ℝ}

/-- Same physical POVM, one Lipschitz decoder, and a finite menu of projected
preparations at each resolution. The error tends to zero uniformly in both
launch magnitude and signed time for these prepared families. -/
theorem uniform_self_calibration (h : LocalBounds us a C L) (hT : 0 < T)
    (hc : ContDiffAt ℝ 1 (Function.uncurry Γ) (p,0))
    (hi : ∀ᶠ b in 𝓝 p, Γ b 0 = Stripe.data s H b)
    (hq : ∀ᶠ b in 𝓝 p, Segment us a T ε (Γ b) ∧ ∃ V, Speed us T (Γ b) V)
    (hp : Stripe.SmallWave p) (hn : p ≠ 0) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    (∀ hbar, Sample.IsPOVM (measurement β ρ h.window hbar)) ∧
    ∃ (D : ℝ × ℝ → ℝ × ℝ) (K : ℝ≥0) (R : ℝ), LipschitzWith K D ∧
      0 < R ∧ R ≤ T ∧ R < |p| ∧
      (∀ b ∈ Metric.closedBall p R, Corresponds h.window T ε (Γ b) ∧
        ∀ t, |t| ≤ R → D (channels β ρ h.window Γ (b,t)) = (b,t)) ∧
      ∃ Ψ : (Metric.closedBall p R) → ℝ → ↥neutral,
        (∀ b : Metric.closedBall p R, Initialized (Motion.label β ρ (Γ b) 0) (Ψ b)) ∧
        (∀ hbar, (range (fun b => Ψ b hbar)).Finite) ∧
        ∀ η > 0, ∀ e > 0, ∀ᶠ hbar in 𝓝[>] (0:ℝ), ∀ b : Metric.closedBall p R,
          ∀ t, |t| ≤ R →
            Joint.riskAt (kMeter β ρ h.window) (sensor β ρ h.window) D β ρ h.window
              (Ψ b) b η hbar t < e := by
  obtain ⟨hM,D,K,r,hD,hr,ht,hp',hread⟩ := self_calibration h hT hc hi hq hp hn β ρ
  obtain ⟨δ,hδ,hδ'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hi
  let R := min r δ
  let J := Metric.closedBall p R
  have hl : R ≤ r := min_le_left _ _
  have hb (b : J) : |b.val - p| ≤ r := by
    rw [← Real.dist_eq]
    exact (Metric.mem_closedBall.mp b.property).trans hl
  have hj (b : J) : Γ b.val 0 = Stripe.data s H b.val :=
    hδ' (Metric.closedBall_subset_closedBall (min_le_right r δ) b.property)
  let α : J → Labels := fun b => Motion.label β ρ (Γ b.val) 0
  have hα : Continuous α := by
    have he : α = fun b : J => AntiWick.Infinite.Packet.Chart.canonical β ρ
        (Stripe.data s H b).2.1 (Stripe.data s H b).2.2 := by
      funext b
      dsimp only [α,Motion.label]
      rw [hj]
    rw [he]
    exact (Osgood.canonical_continuous β ρ).comp
      ((Stripe.data_continuous s H).snd.comp continuous_subtype_val)
  choose ψ hψ using fun b : J => (hread b.val (hb b)).2.2.1
  refine ⟨hM,D,K,R,hD,lt_min hr hδ,hl.trans ht,hl.trans_lt hp',?_,?_⟩
  · intro b hble
    have hx := hread b (hb ⟨b,hble⟩)
    exact ⟨hx.2.1,fun t hy => hx.1 t (hy.trans hl)⟩
  refine Joint.uniformize _ _ D (isCompact_closedBall _ _) hα ψ hψ ?_
  intro b η hη e he
  filter_upwards [(hread b.val (hb b)).2.2.2 (ψ b) (hψ b).localized η hη e he]
    with hbar hh t ht' using hh t (ht'.trans hl)

#print axioms uniform_self_calibration
end ADM.Slice.Rod.StripeClock
