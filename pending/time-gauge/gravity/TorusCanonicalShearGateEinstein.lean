import TorusCanonicalShearGateStatistics
import SliceBranchMeterBase

/-! # Separation, nonzero coherence and strict loss on the common clock window -/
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


variable (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
  (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
  (ρ : TorusQuantum.Width) (i : Site)


include hb in
/-- A single gain (ν=1) resolves the two histories with a quantitative cost
in fringe visibility. The scalar lower bound vanishes at the common launch. -/
theorem separation (hs : ADM.Slice.Distinct.Separated q₁ q₂) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ min T₁ T₂ → ∀ k : Site,
      let F := run w β ρ j i p₁ p₂ h t
      let gap := 7/16 * Readout.speed u a j p₁ * |t|
      gap - δ < |distinguish i k F a ρ j h 1| ∧
      7/8 - δ < interference i k F a ρ j h 1 ∧
      interference i k F a ρ j h 1 < 1 - gap^2/2 + δ := by
  filter_upwards [contrasts q₁ q₂ w hb β ρ i zero_le_one hδ] with h hh t ht k
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ht
  have hd := ADM.Slice.Branch.pointer_bound q₁ w h₁
  have he := ADM.Slice.Branch.pointer_bound q₂ w h₂
  obtain ⟨hsig,hvis⟩ := hh t ht 1 (by simp) k
  rw [one_mul] at hvis
  let d := Readout.pointer u a γ₁ j t
  let e := Readout.pointer u a γ₂ j t
  let gap := 7/16 * Readout.speed u a j p₁ * |t|
  have hgap : gap ≤ (7/8)*|d-e| := by
    unfold gap d e
    linarith only [ADM.Slice.Distinct.candidate_gap hs w.pos h₁ h₂]
  have hg : 0 ≤ gap := by
    have hp := Readout.speed_pos w.pos q₁.clock
    unfold gap
    positivity
  refine ⟨?_,?_,?_⟩
  · have hx := lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub _ _) hsig
    have hu := hgap.trans (response_gap hd he)
    exact sub_lt_iff_lt_add.mpr (hu.trans_lt (by
      linarith only [(abs_lt.mp hx).1]))
  · exact sub_lt_iff_lt_add.mpr (by
      linarith only [(abs_lt.mp hvis).1,preserved hd he])
  · have hl : gap^2 / 2 ≤ 1 - Real.cos (d-e) := by
      exact le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hg hgap 2)
        (by norm_num)) (lost hd he)
    change _ < 1 - gap^2/2 + δ
    unfold d e at hl
    linarith only [(abs_lt.mp hvis).2, hl]

include hb in
/-- At a fixed nonzero time the finite-h signal is already nonzero and the
echo both retains coherence and differs strictly from the undisturbed value. -/
theorem nontrivial (hs : ADM.Slice.Distinct.Separated q₁ q₂)
    (ht : |t| ≤ min T₁ T₂) (ht₀ : t ≠ 0) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ k : Site,
      let F := run w β ρ j i p₁ p₂ h t
      distinguish i k F a ρ j h 1 ≠ 0 ∧
      3/4 < interference i k F a ρ j h 1 ∧ interference i k F a ρ j h 1 < 1 := by
  let g := 7/16 * Readout.speed u a j p₁ * |t|
  have hg : 0 < g := by
    have hp := Readout.speed_pos w.pos q₁.clock
    unfold g
    positivity
  let δ := min g (min (1/8) (g^2/2))
  have hp : 0 < δ := by unfold δ; positivity
  filter_upwards [separation q₁ q₂ w hb β ρ i hs hp] with h hh k
  obtain ⟨h₁,h₂,h₃⟩ := hh t ht k
  have ha : δ ≤ g := min_le_left _ _
  have hb : δ ≤ 1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hc : δ ≤ g^2/2 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨abs_pos.mp (lt_of_le_of_lt (sub_nonneg.mpr ha) h₁),
    lt_of_le_of_lt (by linarith only [hb]) h₂,
    lt_of_lt_of_le h₃ (by change 1 - g^2/2 + δ ≤ 1;linarith only [hc])⟩

#print axioms separation
#print axioms nontrivial
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
