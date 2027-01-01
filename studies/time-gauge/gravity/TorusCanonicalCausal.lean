import TorusCanonicalCausalSuccess
import TorusCanonicalProtocolPoint
import TorusCanonicalOneSystem

/-! # A calibrated order comparison on a single system with a clock tape -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Causal
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.LocalAction.Torus (chord)
open ADM.Slice.Tidal
open Smear (Profile)
open Fock.Pulse (localUnitary)
open Measurement (epoch signal)
open Pair.Sample (IsPOVM ev ev_eq)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1400000
variable {s c a δ σ ε C : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K : Set Fock.Space} {Z : Set X}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Spectrum (ArrayClock Protocol displacement_pos)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {τ : ℝ} {p₀ : Profile τ} {b₀ : Slot}
  {L : ArrayClock p₀ b₀ s c a} {R : Protocol P L K} {N : ℝ → ℕ}


/-- Clock resolution n^(-1/4) is a convenient choice. More generally
`penalty_limit` covers every resolution e with n e² tending to infinity. -/
theorem Together.precise (H : Together R N p q b b) {r t : Reading a}
    {l j : ℝ} {y z : X} (hc : Contrast p q b s c r t l j y z) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ‖x‖ = 1 → ∀ u₀ : Reading a,
      1 - ε < Causal.success R (N h) p q b b h β u₀ x (trial r t l j y y) 1 (R.radiusAt h) ∧
      1 - ε < Causal.success R (N h) p q b b h β u₀ x (trial r t l j y z) 0 (R.radiusAt h) := by
  have hl : Tendsto (fun h => (R.steps h:ℝ) * (R.radiusAt h)^2) (𝓝[>] (0:ℝ)) atTop := by
    refine ((tendsto_pow_atTop (α:=ℝ) (by decide : 2 ≠ 0)).comp R.radius_rate.2).congr' ?_
    filter_upwards with h
    simp only [Function.comp_def,mul_pow,Real.sq_sqrt (Nat.cast_nonneg (R.steps h))]
  filter_upwards [H.success hc,R.grows.eventually (eventually_gt_atTop 0),
    (penalty_limit R hl).eventually (gt_mem_nhds he)] with h hh hn hlim β hm x hx hx1 u₀
  have hr : 0 < R.radiusAt h := by unfold Protocol.radiusAt; positivity
  have hi := hh β hm x hx hx1 u₀ _ hr
  exact ⟨(sub_lt_sub_left hlim 1).trans_le hi.1,(sub_lt_sub_left hlim 1).trans_le hi.2⟩

/-- Existence on the nonlinear neutral chart. Both settings use the same
clock, times, strengths, profiles, tensor slot and initial preparation.
Only the second center is changed. The two settings are alternative runs. -/
theorem physical (s : ℝ) (hc : c ≠ 0) (ρ : TorusQuantum.Width)
    (p : Profile δ) (q : Profile σ) (b : Slot) (hK : IsCompact K)
    {y z : X} (hyz : δ + σ < chord y z) {e radius : ℝ} (he : 0 < e) (hr : 0 < radius) :
    ∃ (u : Atlas s c) (a : ℝ) (w : Window u a) (D : Layout Fock.six)
      (P : Apparatus ρ w D) (L : ArrayClock p b s c a)
      (N : ℝ → ℕ) (R : Protocol P L K) (r t : Reading a) (j : ℝ),
      0 < a ∧ Pair.Matched s (Pair.frame s) ∧ (∀ i, ‖L.site i‖ < radius) ∧
      r.val = 0 ∧ 0 < t.val ∧ t.val < e ∧ j ≠ 0 ∧ Contrast p q b s c r t 1 j y z ∧
      Tendsto N (𝓝[>] (0:ℝ)) atTop ∧ Together R N p q b b ∧
      Tendsto R.radiusAt (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ ε > (0:ℝ), ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
        ∀ x ∈ K, ‖x‖ = 1 → ∀ u₀ : Reading a,
        1 - ε < Causal.success R (N h) p q b b h β u₀ x (trial r t 1 j y y) 1 (R.radiusAt h) ∧
        1 - ε < Causal.success R (N h) p q b b h β u₀ x (trial r t 1 j y z) 0 (R.radiusAt h) := by
  obtain ⟨u⟩ := TorusAtlas.atlas_exists s hc
  obtain ⟨a,w⟩ := TorusAtlas.Clip.window_exists u
  obtain ⟨D⟩ := layout_exists Fock.six
  obtain ⟨P,_⟩ := apparatus_exists ρ w D (fun _ => 0)
  obtain ⟨L,hL⟩ := Spectrum.array_exists p b s hc w.pos.le hr
  obtain ⟨N,R,hN,_,_,hR⟩ := together_exists P L p q b b hc hK
  obtain ⟨r,t,hr₀,ht₀,ht,j,hj,hcontrast⟩ := contrast_exists p q b s hyz w.pos hc one_ne_zero he
  exact ⟨u,a,w,D,P,L,N,R,r,t,j,w.pos,fun _ => rfl,hL,hr₀,ht₀,ht,hj,hcontrast,
    hN,hR,R.radius_rate.1,fun _ hε => hR.precise hcontrast hε⟩

#print axioms Together.precise
#print axioms physical

end ADM.Quantum.Osgood.Quadratic.Canonical.Causal
