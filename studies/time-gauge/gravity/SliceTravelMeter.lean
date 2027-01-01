import SliceTravelBase
import TorusSharpGenerator
import TorusMotionLaunch

/-! # The calibrated, bounded shear observable in the Einstein sector -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology
open Quantum
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.TorusAtlas.Homogeneous (reading reading_exact signal)
open Quantum.Motion (Launch WaveBounds label)
open Quantum.Motion.Readout (detector meter pointer speed speed_pos)
open Quantum.Sharp.Free (path U_eq_packet)
open Quantum.AntiWick.Infinite (neutral physical_norm)
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.Osgood (packetState clockK atPlanck)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε δ p r t h : ℝ} {u : Atlas s c}
  {γ : ℝ → TorusAtlas.State} {j : Fin 5} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

/-- The classical symbol reads normalized metric shear throughout the inner
slot. Neither homogeneity nor satisfaction of the constraints is required. -/
theorem shear_symbol (w : Window u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (j : Fin 5) {d : TorusAtlas.State} (hd : TorusAtlas.Ball s u.t d)
    (hj : |d.2.1.1 j| < a/2) :
    (detector a ρ j).value (AntiWick.Infinite.Packet.Chart.canonical β ρ d.2.1 d.2.2) =
      a⁻¹ * reading j (u.q d) := by
  change TorusAtlas.Clip.single 1 ((a⁻¹ • Osgood.shearX ρ)
    (AntiWick.Infinite.Packet.Chart.canonical β ρ d.2.1 d.2.2 (.inl j))) = _
  rw [ContinuousLinearMap.smul_apply,smul_eq_mul,Osgood.shearX_canonical,reading_exact hd]
  apply Osgood.shear_clip_eq zero_lt_one
  rw [abs_mul,abs_of_pos (inv_pos.mpr w.pos),inv_mul_lt_iff₀ w.pos]
  linarith only [hj]

/-- The shear appearing in the symbol of the detector moves strictly on
the actual vacuum solution, in every choice of shear launch direction. -/
theorem moving_slot (q : Launch u a j p T ε γ) (hr : |r| ≤ T) (ht : |t| ≤ T)
    (hrt : r < t) :
    reading j (u.q (γ r)) < reading j (u.q (γ t)) ∧ (γ r).2.1.1 j < (γ t).2.1.1 j := by
  have he : reading j (u.q (γ r)) < reading j (u.q (γ t)) :=
    q.clock.strict (q.inside hr) (q.inside ht) hrt
  refine ⟨he,?_⟩
  rw [reading_exact (q.clock.inside r (q.inside hr)),
    reading_exact (q.clock.inside t (q.inside ht))] at he
  exact he

/-- Independent of h, time, the wave frame and the shear width. -/
def pathPrice (w : Window u a) := max 1 (|-4/c| * w.major)

theorem pathPrice_pos (w : Window u a) : 0 < pathPrice w :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem path_bound (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h t : ℝ) : ‖(path β ρ w h).H t‖ ≤ pathPrice w := by
  let K := clockK (atPlanck β h) ρ w t
  have hb : ‖K.act‖ ≤ K.cap := physical_norm _ _ K.bounded K.invariant
  exact hb.trans (le_max_right _ _)

/-- Two readings on the same initial packet imply displacement in operator
norm up to an arbitrarily small, time-uniform additive error. -/
theorem travel_gap (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (hp : Localized (label β ρ γ 0) ψ) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ r t, |r| ≤ T → |t| ≤ T →
      speed u a j p * |t-r| ≤
        ‖view (path β ρ w h) h (meter a ρ j h) t -
          view (path β ρ w h) h (meter a ρ j h) r‖ + δ := by
  have hs := Motion.Readout.strong q.segment w hb hp j
  filter_upwards [self_mem_nhdsWithin,hs (δ/2) (half_pos hδ)] with h hh he r t hr ht
  have hg := view_gap (path β ρ w h) h (meter a ρ j h) (hp.unit h hh) r t
    (pointer u a γ j r) (pointer u a γ j t)
  rw [U_eq_packet β ρ w hh ψ t,U_eq_packet β ρ w hh ψ r] at hg
  refine (Motion.Readout.separated w.pos q.clock q.segment.margin ht hr).trans (hg.trans ?_)
  rw [add_assoc]
  exact add_le_add le_rfl ((add_le_add (lt_of_abs_lt (he t ht)).le
    (lt_of_abs_lt (he r hr)).le).trans_eq (add_halves _))

/-- A single detector, fixed across both observation times, compels a
velocity commutator on every subinterval of fixed positive minimum length. -/
theorem travel_separated (q : Launch u a j p T ε γ) (w : Window u a)
    (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ r t, |r| ≤ T → |t| ≤ T → δ ≤ |t-r| →
      let A := path β ρ w h
      let Y := meter a ρ j h
      speed u a j p / 2 * |t-r| ≤ ‖view A h Y t - view A h Y r‖ ∧
        ∃ v ∈ uIcc r t, (speed u a j p / 2)^2 / (2 * pathPrice w) * h ≤
          ‖view A h Y v * velocity A h Y v - velocity A h Y v * view A h Y v‖ := by
  have hs := half_pos (speed_pos w.pos q.clock)
  have he := travel_gap q w hb (q.segment.localized β ρ) (mul_pos hs hδ)
  filter_upwards [self_mem_nhdsWithin,he] with h hh hm r t hr ht hrt
  dsimp only
  have hd : speed u a j p / 2 * |t-r| ≤
      ‖view (path β ρ w h) h (meter a ρ j h) t -
        view (path β ρ w h) h (meter a ρ j h) r‖ := by
    linarith only [hm r t hr ht,mul_le_mul_of_nonneg_left hrt hs.le]
  exact ⟨hd,travel_witness _ hh (Motion.Readout.hermitian a ρ j h)
    (pathPrice_pos w) (path_bound β ρ w h) hs.le (hδ.trans_le hrt) hd⟩

#print axioms shear_symbol
#print axioms moving_slot
#print axioms path_bound
#print axioms travel_gap
#print axioms travel_separated

end ADM.Slice
