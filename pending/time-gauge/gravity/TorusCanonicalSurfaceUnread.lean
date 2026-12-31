import TorusCanonicalSurfaceHardware

/-! # Direct and unconditioned follow-up separation with one finite input list -/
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


open TorusAtlas.Clip.Boundary (particles)
variable {P : Apparatus ρ w D} {N : ℝ → ℕ} {b d : Trial}
variable {x y : Fock.Space} {r v : ℝ} {h : ℝ} {n : ℕ}

def Built.after (W : Built P h n b) (j : ℕ) (r : ℝ)
    (β : ScaleTT.Frame) (t : Reading a) (y : ↥neutral) : ℝ :=
  let z := W.back j r β t y
  Back.estimate j z.prior z.discarded

/-- Both distinctions can be made on the same finite input list. An 'after'
test uses both real quadratures, with no postselection on the order ports. -/
theorem separate_unread (hb : Calibrated P N b) (hd : Calibrated P N d)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : b.prob x r ≠ d.prob y v)
    (hK : IsCompact K) :
    ∃ j k : ℕ, 0 < j ∧ 0 < k ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, Nonempty (Built P h (N h) b) ∧ Nonempty (Built P h (N h) d) ∧
      ∃ Y : Finset ↥neutral, (∀ y ∈ Y, y ∈ particles ∧ ‖y‖ = 1) ∧
      ∀ z ∈ K, ‖z‖ = 1 → ∃ y₀ ∈ Y, ‖y₀-P.initial h z‖ ≤ h ∧
        ∀ (W : Built P h (N h) b) (Z : Built P h (N h) d),
        ∀ β γ : ScaleTT.Frame, Pair.Matched s β → Pair.Matched s γ →
        ∀ t u : Reading a,
        |b.prob x r - d.prob y v| / 2 < |W.play r β t y₀ - Z.play v γ u y₀| ∧
        |b.prob x r - d.prob y v| / 2 < |W.after j r β t y₀ - Z.after k v γ u y₀| := by
  obtain ⟨j,hj,h₁⟩ := hb.back_action |r| hK
  obtain ⟨k,hk,h₂⟩ := hd.back_action |v| hK
  refine ⟨j,k,hj,hk,?_⟩
  have he : 0 < |b.prob x r - d.prob y v| / 4 := by
    have hf := abs_pos.mpr (sub_ne_zero.mpr hne)
    positivity
  filter_upwards [separate_finite hb hd hx hy hne hK,h₁.recover hj he,h₂.recover hk he]
    with h hh hf hg
  obtain ⟨hW,hZ,Y,hY,hclose⟩ := hh
  refine ⟨hW,hZ,Y,hY,?_⟩
  intro z hz hu
  obtain ⟨y₀,hy₀,h₀,hgap⟩ := hclose z hz hu
  refine ⟨y₀,hy₀,h₀,?_⟩
  intro W Z β γ hm hn t u
  refine ⟨hgap W Z β γ hm hn t u,spread ?_ ?_⟩
  · conv_lhs => arg 1; arg 2; rw [b.independent r hx hu]
    exact (hf W z hz hu y₀ (hY y₀ hy₀).2 h₀ β hm t r le_rfl).2.2
  · conv_lhs => arg 1; arg 2; rw [d.independent v hy hu]
    exact (hg Z z hz hu y₀ (hY y₀ hy₀).2 h₀ γ hn u v le_rfl).2.2

#print axioms separate_unread
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
