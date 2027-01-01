import TorusCanonicalShearGateBoth

/-! # Two genuine Einstein launches with a finite order-record disturbance -/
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

namespace Regraph
open ADM.Slice.Branch.Coherent (select select_apply select_fix select_projection)
variable {U : Datum} {x y : ↥neutral}

open ADM.Slice.Branch.Coherent (select_born projection_norm)
variable {W : End} {d₁ d₂ : ℝ} {μ ν : Word}

variable (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
  (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
  (ρ : TorusQuantum.Width) (J : Reserve E) (R : ℕ) (hm : Tendsto M atTop atTop)
  (g : Valid U) (m : Mark) (hn : μ ≠ ν)


include hb hm hn in
/-- One graph, one TT phase comparison, all times in the common window.
The same admitted error controls resolution, retained coherence, and disturbance. -/
theorem separates (hs : ADM.Slice.Distinct.Separated q₁ q₂) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ t : ℝ, |t| ≤ min T₁ T₂ →
      let x := branchKet J R a ρ j p₁ h μ
      let y := branchKet J R a ρ j p₂ h ν
      let S := 3/16 * Readout.speed u a j p₁ * |t|
      S-δ < |portGap J R M w β ρ j g m n L h t x y| ∧
      15/16-δ < echoGap J R M w β ρ j g m n L h t x y ∧
      echoGap J R M w β ρ j g m n L h t x y < 1-S^2/4+δ := by
  filter_upwards [both q₁ q₂ w hb β ρ J R hm g m hn hδ] with n h₀
  filter_upwards [h₀] with L hL
  filter_upwards [hL] with h hh t ht
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ht
  have hd := ADM.Slice.Branch.pointer_bound q₁ w h₁
  have he := ADM.Slice.Branch.pointer_bound q₂ w h₂
  have hd' := Real.abs_sin_le_abs.trans hd
  have he' := Real.abs_sin_le_abs.trans he
  obtain ⟨hsig,hvis⟩ := hh t ht
  have hA := ADM.Slice.Distinct.candidate_gap hs w.pos h₁ h₂
  let S := 3/16 * Readout.speed u a j p₁ * |t|
  have hnS : 0 ≤ S := by
    have hp := Readout.speed_pos w.pos q₁.clock
    unfold S
    positivity
  have hg : S ≤ (7/8)*|Real.sin (pointer u a γ₁ j t) - Real.sin (pointer u a γ₂ j t)| := by
    unfold S
    linarith only [hA,sin_gap hd he,abs_nonneg (pointer u a γ₁ j t - pointer u a γ₂ j t)]
  have hl := (div_le_div_of_nonneg_right (pow_le_pow_left₀ hnS hg 2)
    (show (0:ℝ) ≤ 2 by norm_num)).trans (lost hd' he')
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have hu := (abs_lt.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans_lt hsig)).1
    linarith only [hu,hA,gap hd he]
  · linarith only [(abs_lt.mp hvis).1,preserved hd' he']
  · unfold S at hl
    linarith only [(abs_lt.mp hvis).2,hl]

include hb hm hn in
/-- Uniform strict inequalities on every common subinterval a positive distance from launch. -/
theorem reaction (hs : ADM.Slice.Distinct.Separated q₁ q₂) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ t : ℝ, d ≤ |t| → |t| ≤ min T₁ T₂ →
      let x := branchKet J R a ρ j p₁ h μ
      let y := branchKet J R a ρ j p₂ h ν
      portGap J R M w β ρ j g m n L h t x y ≠ 0 ∧
      7/8 < echoGap J R M w β ρ j g m n L h t x y ∧
      echoGap J R M w β ρ j g m n L h t x y < 1 := by
  let S := 3/16 * Readout.speed u a j p₁
  let δ := min (S*d) (min (1/16) ((S*d)^2/4))
  have hp : 0 < S := by
    have hk := Readout.speed_pos w.pos q₁.clock
    unfold S
    positivity
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [separates q₁ q₂ w hb β ρ J R hm g m hn hs hδ] with n h₀
  filter_upwards [h₀] with L hL
  filter_upwards [hL] with h hh t ht ht'
  obtain ⟨h₁,h₂,h₃⟩ := hh t ht'
  have hs := mul_le_mul_of_nonneg_left ht hp.le
  have h₄ : δ ≤ S*|t| := (min_le_left _ _).trans hs
  have h₅ : δ ≤ 1/16 := (min_le_right _ _).trans (min_le_left _ _)
  have h₆ : δ ≤ (S*|t|)^2/4 := (min_le_right _ _).trans ((min_le_right _ _).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2) (by norm_num)))
  exact ⟨abs_pos.mp (lt_of_le_of_lt (sub_nonneg.mpr h₄) h₁),
    lt_of_le_of_lt (by linarith only [h₅]) h₂,
    lt_of_lt_of_le h₃ (by change 1-(S*|t|)^2/4+δ ≤ 1; linarith only [h₆])⟩

#print axioms separates
#print axioms reaction
end Regraph
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
