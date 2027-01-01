import TorusCanonicalShearGateSensor

/-! # Uniformly nonzero resolution and coherence at finite resources -/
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

variable {Y : ℝ → ℝ → End} {d : ℝ → ℝ} {J : Reserve E} {R : ℕ}

open Surface (Source Trial)
open Pair.Sample (IsPOVM)
open ADM.Slice.GraphFlux (chance)

variable {M : ℕ → Marks} {Z : ℝ → ℝ → End} {e : ℝ → ℝ}

variable {A B : Wire} {b : ℝ → Surface.Trial} {r : ℝ → ℝ}

namespace Synthesis
open ADM.Slice.Block (join join_sq)
open ADM.Slice.Pointer (Ports)
open ADM.Slice.Pair (Op)

variable {P Q : End} {α l : ℝ}

variable {D D' : Device} {e e' : ℝ} {L : Marks} {n k : ℕ}

open Regraph (cat cat_norm contrast visibility bright_eq)
open ADM.Slice.Branch.Coherent (select select_projection select_born)
variable {x y : ↥neutral}

open ADM.Slice.Branch (normalized normalized_unit)
open ADM.Slice.Branch.Coherent (align align_unit align_inner align_orthogonal half_scale)
variable {x' y' : ↥neutral}

open Regraph (Mark Datum Valid period quadrature records)
variable {U : Datum}
variable (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
  (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
  (ρ : TorusQuantum.Width) (J : Reserve E) (R : ℕ) (hm : Tendsto M atTop atTop)
  (g : Valid U) (m : Mark)


/-- A single order circuit. Its signed inputs have equal branch weights and
are exactly orthogonal. They lose some, but not all, of their fringe. -/
structure Witness (D : Device) (x y : ↥neutral) (δ : ℝ) : Prop where
  gate : D ∈ unitary Device
  first : ‖x‖ = 1
  second : ‖y‖ = 1
  bright : ‖pair x y 1‖ = 1
  dark : ‖pair x y (-1)‖ = 1
  orth : ⟪pair x y 1,pair x y (-1)⟫_ℂ = 0
  before : coherence 1 x y = 1
  detection : δ < |yes D x - yes D y|
  preserved : 7/8 < coherence D x y
  lost : coherence D x y < 1-δ

def margin (_w : Window u a) (j : Fin 5) (p d : ℝ) :=
  let S := 3/16 * Readout.speed u a j p * d
  min (S/4) (min (1/32) (S^2/16))

theorem margin_pos (q : Launch u a j p T ε γ) {d : ℝ} (hd : 0 < d) :
    0 < margin w j p d := by
  have hr := Readout.speed_pos w.pos q.clock
  unfold margin
  dsimp only
  positivity

include hb hm in
theorem witness (hs : ADM.Slice.Distinct.Separated q₁ q₂)
    (hK : IsCompact K) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ t : ℝ, d ≤ |t| → |t| ≤ min T₁ T₂ → ∀ x ∈ K, ‖x‖ = 1 → ∀ y ∈ K, ‖y‖ = 1 →
      Witness (sensor J R M w β ρ j g m n k L h t)
        (pre J R a ρ j p₁ h x) (pre J R a ρ j p₂ h y) (margin w j p₁ d) := by
  have he := margin_pos w q₁ hd
  filter_upwards [simultaneous q₁ q₂ w hb β ρ J R hm g m hs hK he] with n hn
  filter_upwards [hn] with k hk
  filter_upwards [hk] with L hL
  filter_upwards [hL] with h hh t ht ht' x hx hx' y hy hy'
  obtain ⟨hu,hp,hq,ho,hI,ha,hr,hc⟩ := hh t ht' x hx hx' y hy hy'
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ht'
  have hD := ADM.Slice.Branch.pointer_bound q₁ w h₁
  have hE := ADM.Slice.Branch.pointer_bound q₂ w h₂
  have hg := ADM.Slice.Distinct.candidate_gap hs w.pos h₁ h₂
  let S := 3/16 * Readout.speed u a j p₁ * d
  have hs' := Readout.speed_pos w.pos q₁.clock
  have hnS : 0 ≤ S := by unfold S; positivity
  have hm₁ : margin w j p₁ d ≤ S/4 := min_le_left _ _
  have hm₂ : margin w j p₁ d ≤ 1/32 := (min_le_right _ _).trans (min_le_left _ _)
  have hm₃ : margin w j p₁ d ≤ S^2/16 := (min_le_right _ _).trans (min_le_right _ _)
  have hg' := mul_le_mul_of_nonneg_left ht hs'.le
  refine ⟨hu,((pre _ _ _ _ _ _ _).norm_map x).trans hx',((pre _ _ _ _ _ _ _).norm_map y).trans hy',
    hp,hq,ho,hI,?_,?_,?_⟩
  · have hR : S ≤ |Regraph.response (pointer u a γ₁ j t) -
        Regraph.response (pointer u a γ₂ j t)| := by
      unfold S
      linarith only [Regraph.gap hD hE,hg',hg]
    have hs := (abs_lt.mp ha)
    have ht := (abs_lt.mp hr)
    by_contra! H
    rw [abs_le] at H
    have hx := abs_le.mpr (show -(3 * margin w j p₁ d) ≤
        Regraph.response (pointer u a γ₁ j t) - Regraph.response (pointer u a γ₂ j t) ∧
        Regraph.response (pointer u a γ₁ j t) - Regraph.response (pointer u a γ₂ j t) ≤
        3*margin w j p₁ d by constructor <;> linarith only [hs,ht,H])
    linarith only [hx,hR,he,hm₁]
  · unfold visibilityLaw at hc
    linarith only [hm₂,(abs_lt.mp hc).1,preserved (Real.abs_sin_le_abs.trans hD)
      (Real.abs_sin_le_abs.trans hE)]
  · have hl : S ≤ 7/8*|Real.sin (pointer u a γ₁ j t) - Real.sin (pointer u a γ₂ j t)| := by
      unfold S
      linarith only [Regraph.sin_gap hD hE,hg,hg',abs_nonneg (pointer u a γ₁ j t -
        pointer u a γ₂ j t)]
    have hl' := pow_le_pow_left₀ hnS hl 2
    unfold visibilityLaw at hc
    linarith only [hm₃,hl',(abs_lt.mp hc).2,lost (Real.abs_sin_le_abs.trans hD)
      (Real.abs_sin_le_abs.trans hE),he]

#print axioms margin_pos
#print axioms witness
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
