import TorusCanonicalShearGateLaunchPair

/-! # Uncalibrated reflections work on a punctured interval of Einstein data -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
open ADM.Slice (kick kick_unitary kick_intertwine)
open ADM.Slice.GroupLaw (kick_zero kick_add)
open ADM.Gowdy.Weyl (phase phase_zero phase_norm phase_add phase_star)
open Causal (gate arm apply_norm order_povm controlled controlled_apply)
open Successive (Complete fork fork_complete)
variable {i : Site} {U V G : End}

open AntiWick.Infinite (vacuum vacuum_unit)
open ADM.Slice.Pointer (Gate)
open Pair.Sample (ev)
open Readout (meter pointer)
variable {s c a T ε p h t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
  {j : Fin 5} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {p₁ p₂ T₁ T₂ ε₁ ε₂ : ℝ}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}

open ADM.Slice.Kick (pulse pulse_norm pulse_unitary pulse_eq_kick)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {w : Window u a}
  {K : Set Fock.Space} {δ C : ℝ}

namespace Counter
open TorusAtlas.Homogeneous (datum datum_eq datum_zero datum_pure local_trajectory initialSpeed
  reading_exact)
open AntiWick.Infinite.Packet (Localized Shear.label)
open ADM.Slice.Kick (packet_start seat_localized pulse_close error_limit)

theorem Ray.derivative (r : Ray u a j p T ε γ) :
    HasDerivAt (pointer u a γ j) (a⁻¹ * initialSpeed u j p) 0 := by
  have hd := r.segment.solution.signal_deriv j r.segment.solution.start
  rw [r.initial] at hd
  exact hd.const_mul _

theorem Ray.zero (r : Ray u a j p T ε γ) :
    pointer u a γ j 0 = 0 := by
  rw [pointer,TorusAtlas.Homogeneous.signal,
    reading_exact (r.segment.solution.inside 0 r.segment.solution.start),r.initial,datum_eq]
  exact mul_zero _

theorem Ray.shorten (r : Ray u a j p T ε γ) (ht : 0 < t) (hm : t ≤ T) :
    Ray u a j p t ε γ :=
  ⟨⟨r.segment.solution,r.segment.start,ht.le,hm.trans r.segment.interval,
    hm.trans_lt r.segment.margin,fun z hz => r.segment.small z (hz.trans hm)⟩,r.initial,ht⟩

def rise (u : Atlas s c) (a : ℝ) (j : Fin 5) (p : ℝ) :=
  |a⁻¹ * initialSpeed u j p - a⁻¹ * initialSpeed u j (-p)|/2

structure Mirrored (u : Atlas s c) (a : ℝ) (j : Fin 5) (p T ε₁ ε₂ : ℝ)
    (γ₁ γ₂ : ℝ → TorusAtlas.State) : Prop where
  positive : Ray u a j p T ε₁ γ₁
  reflected : Ray u a j (-p) T ε₂ γ₂
  rate : 0 < rise u a j p
  gap : ∀ t, |t| ≤ T → rise u a j p * |t| ≤
    |pointer u a γ₁ j t - pointer u a γ₂ j t|

theorem mirrored (w : Window u a) (j : Fin 5) :
    ∀ᶠ p in 𝓝[≠] (0:ℝ), ∃ T ε₁ ε₂ γ₁ γ₂, Mirrored u a j p T ε₁ ε₂ γ₁ γ₂ := by
  have hn : Tendsto (fun p : ℝ => -p) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0:ℝ)
  filter_upwards [(local_ray w j).filter_mono nhdsWithin_le_nhds,
    (hn.eventually (local_ray w j)).filter_mono nhdsWithin_le_nhds,opposite_speed u j]
    with p hp hq hs
  obtain ⟨T₁,ε₁,γ₁,q₁⟩ := hp
  obtain ⟨T₂,ε₂,γ₂,q₂⟩ := hq
  have hd : a⁻¹ * initialSpeed u j p - a⁻¹ * initialSpeed u j (-p) ≠ 0 := by
    rw [← mul_sub];exact mul_ne_zero (inv_ne_zero w.pos.ne') hs
  have he := linear_gap (q₁.derivative.sub q₂.derivative)
    (show pointer u a γ₁ j 0 - pointer u a γ₂ j 0 = 0 by rw [q₁.zero,q₂.zero,sub_zero]) hd
  obtain ⟨D,hD,hg⟩ := Metric.mem_nhds_iff.mp he
  let T := min (min T₁ T₂) (D/2)
  have ht : 0 < T := lt_min (lt_min q₁.duration q₂.duration) (half_pos hD)
  refine ⟨T,ε₁,ε₂,γ₁,γ₂,q₁.shorten ht ((min_le_left _ _).trans (min_le_left _ _)),
    q₂.shorten ht ((min_le_left _ _).trans (min_le_right _ _)),half_pos (abs_pos.mpr hd),
    fun t h => hg ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  exact (h.trans (min_le_right _ _)).trans_lt (half_lt_self hD)

#print axioms mirrored
#print axioms Ray.derivative
end Counter
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
