import TorusCanonicalSurfaceBackPhase

/-! # A signed response in the physical state, with the initial ports unread -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index creator creator_sum creator_zero pulse
  pulse_norm inverseAt wave flipIndex probeFactor arm chance)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C : ℝ}


variable {P : Apparatus ρ w D} {N : ℝ → ℕ} {b : Trial}
variable {h : ℝ} {n : ℕ} {r : ℝ} {x : Fock.Space} {y : ↥neutral}

namespace Back

/-- The three characteristics are obtained through binary experiments.
The third is a marginal after the two-order intervention. -/
structure Signature where
  prior : ℂ
  moved : ℂ
  discarded : ℂ

def signature (U V : End) (z : ↥neutral) : Signature :=
  ⟨characteristic U z,characteristic U (V z),discarded U V z⟩

structure Tracks (d : Signature) (ω : ℂ) (ε : ℝ) : Prop where
  denominator : 1/2 < ‖d.prior‖
  moved : ‖d.moved - ω*d.prior‖ < ε
  discarded : ‖d.discarded - ω*d.prior‖ < ε

theorem Tracks.disturbed {d : Signature} {ω : ℂ} (h : Tracks d ω (‖ω-1‖/4)) :
    ‖ω-1‖/4 < ‖d.moved-d.prior‖ ∧ ‖ω-1‖/4 < ‖d.discarded-d.prior‖ :=
  ⟨change h.denominator h.moved,change h.denominator h.discarded⟩

end Back

/-- The program uses strengths r/j and b.strength. Its controls never depend
on the comparison input or on the aperture reading t. -/
def Built.back (W : Built P h n b) (j : ℕ) (r : ℝ)
    (β : ScaleTT.Frame) (t : Reading a) (y : ↥neutral) : Back.Signature :=
  Back.signature (W.U (r/j)) W.V (arrived ρ w h β t y)

/-- A single, finite, accuracy-independent divisor makes the denominator
safe for the entire compact set of launches and bounded range of strengths. -/
def Response (P : Apparatus ρ w D) (N : ℝ → ℕ) (b : Trial)
    (K : Set Fock.Space) (C : ℝ) (j : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ W : Built P h (N h) b,
    ∀ x ∈ K, ∀ y : ↥neutral, ‖y‖ = 1 → ‖y-P.initial h x‖ ≤ h →
    ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a, ∀ r : ℝ, |r| ≤ C →
    Back.Tracks (W.back j r β t y) (b.phase (r/j)) ε

theorem Calibrated.back_action (hc : Calibrated P N b) (C : ℝ) (hK : IsCompact K) :
    ∃ j : ℕ, 0 < j ∧ Response P N b K C j := by
  obtain ⟨d,hd,hs⟩ := hc.denominators hK
  obtain ⟨m,hm⟩ := exists_nat_gt (|C|/d)
  have hp : 0 < (m:ℝ) := lt_of_le_of_lt (by positivity) hm
  refine ⟨m,by exact_mod_cast hp,?_⟩
  intro ε he
  filter_upwards [hs,hc.table_report d hK (half_pos he)] with h hh hg W x hx y hy hclose β hk t r hr
  have hr' : |r/(m:ℝ)| ≤ d := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]
    exact (hr.trans (le_abs_self C)).trans ((div_lt_iff₀ hd).mp hm).le
  have hs' := hh W x hx y hy hclose β hk t _ hr'
  have hrp := hg W x hx y hy hclose β hk t _ hr'
  refine ⟨hs',?_,?_⟩
  · exact (Back.moved hrp (arrived_unit ρ w h β t hy)).trans (half_lt_self he)
  · exact (Back.ignored hrp (arrived_unit ρ w h β t hy)).trans_eq (by ring)

/-- For any target fringe distinct from 1/2, both physical changes are
uniformly nonzero at small h. No measurement noise model is assumed. -/
theorem Response.disturbance {j : ℕ} (hj : 0 < j) (hs : Response P N b K C j)
    (hr : |r| ≤ C) (hx : ‖x‖ = 1) (hne : b.prob x r ≠ 1/2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ W : Built P h (N h) b,
      ∀ z ∈ K, ∀ y : ↥neutral, ‖y‖ = 1 → ‖y-P.initial h z‖ ≤ h →
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a,
      let d := W.back j r β t y
      δ < ‖d.moved-d.prior‖ ∧ δ < ‖d.discarded-d.prior‖ := by
  have hn : b.phase (r/j) ≠ 1 := by
    intro hk
    apply hne
    rw [b.prob_im hx,← b.phase_pow r j hj,hk,one_pow,Complex.one_im,sub_zero]
  have hp : 0 < ‖b.phase (r/j)-1‖/4 := by
    have hm := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    positivity
  refine ⟨_,hp,?_⟩
  filter_upwards [hs _ hp] with h hh W z hz y hy hd β hm t
  exact (hh W z hz y hy hd β hm t r hr).disturbed

/-- The signed graph probability, recovered from measurements before and
after the operations, including after forgetting the two-order record. -/
theorem Response.recover {j : ℕ} (hj : 0 < j) (hs : Response P N b K C j)
    (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ W : Built P h (N h) b,
      ∀ x ∈ K, ‖x‖ = 1 → ∀ y : ↥neutral, ‖y‖ = 1 → ‖y-P.initial h x‖ ≤ h →
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a, ∀ r : ℝ, |r| ≤ C →
      let d := W.back j r β t y
      1/2 < ‖d.prior‖ ∧ |Back.estimate j d.prior d.moved - b.prob x r| < ε ∧
        |Back.estimate j d.prior d.discarded - b.prob x r| < ε := by
  obtain ⟨δ,hδ,hp⟩ := Back.power_continuity j he
  filter_upwards [hs _ (half_pos hδ)] with h hh W x hx hu y hy hd β hm t r hr
  have hb := hh W x hx y hy hd β hm t r hr
  refine ⟨hb.denominator,Back.estimate_ok b hu r hj he ?_,Back.estimate_ok b hu r hj he ?_⟩
  · exact hp _ _ (b.phase_norm _) ((Back.ratio hb.denominator (half_pos hδ) hb.moved).trans_eq
      (by ring))
  · exact hp _ _ (b.phase_norm _) ((Back.ratio hb.denominator (half_pos hδ) hb.discarded).trans_eq
      (by ring))

#print axioms Calibrated.back_action
#print axioms Response.disturbance
#print axioms Response.recover
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
