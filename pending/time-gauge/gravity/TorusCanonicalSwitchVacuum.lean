import TorusCanonicalSwitchClock
import TorusCanonicalSwitchConditioning
/-! # Fixed nonzero scale separation in the full nonlinear vacuum chart -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Switch
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusRead (effect effect_apply effect_selfAdjoint effect_idempotent)
open Pair.Sample (ev IsPOVM)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 850000
set_option maxRecDepth 3200
variable {s c a t r h δ ε : ℝ} {u : Atlas s c} {β : ScaleTT.Frame}
  {ρ : TorusQuantum.Width} {w : Window u a}
  {b p x y : ↥neutral}

open Pair (Matched)

structure Fold (p : ↥neutral) (ε : ℝ) : Prop where
  inflation : 2 - ε < ‖raw vacuum p vacuum‖^2
  erased : 1 - ε < ‖(1-effect p) (raw vacuum p vacuum)‖^2
  collapse : ‖raw vacuum p p‖ < ε
  inverse : ∀ B : End, (∀ x, B (raw vacuum p x) = x) → 1 < ε * ‖B‖
  normalized : 1/2 ≤ naive vacuum p vacuum ∧ naive vacuum p vacuum < 1/2 + ε

private theorem fold_of_overlap (hp : ‖p‖ = 1) (he : 0 < ε)
    (hf : ‖⟪p,vacuum⟫_ℂ‖ < min ε 1) : Fold p ε := by
  rw [norm_inner_symm,lt_min_iff] at hf
  have hh := norm_nonneg ⟪vacuum,p⟫_ℂ
  have hs : ‖⟪vacuum,p⟫_ℂ‖^2 < ε := by
    nlinarith only [hf.1,hf.2,hh]
  constructor
  · rw [raw_on_start vacuum_unit hp]
    linarith only [hs]
  · rw [early_loss vacuum_unit hp]
    linarith only [hs]
  · rw [raw_on_end hp,norm_smul,hp,mul_one]
    exact hf.1
  · intro B hB
    have h := inverse_cost hp hB
    have hpos : 0 < ‖B‖ :=
      pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one h) hh
    rw [mul_comm ε]
    exact h.trans_lt (mul_lt_mul_of_pos_left hf.1 hpos)
  · rw [naive_formula vacuum_unit hp]
    have hd : 1 < 2 - ‖⟪vacuum,p⟫_ℂ‖^2 := by nlinarith [hf.2]
    rw [le_div_iff₀ (by linarith only [hd]),div_lt_iff₀ (by linarith only [hd])]
    exact ⟨by nlinarith only [sq_nonneg ‖⟪vacuum,p⟫_ℂ‖],
      by linarith only [hs,mul_lt_mul_of_pos_left hd he,he]⟩

/-- For the same nonlinear path and every macroscopic delay, compare a
near fold with a uniformly transverse choice. There is no arbitrary
normalization or other gravitational system on either side. -/
theorem alternatives (w : Window u a) (ρ : TorusQuantum.Width) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a →
      Fold (Pair.state β ρ w h t) ε ∧
      ∃ C : Chart ↥neutral, Calibrated (clockU (atPlanck β h) ρ w t) vacuum C := by
  filter_upwards [weak w ρ vacuum_unit hd (show 0 < min (min ε 1) (1/32:ℝ) by positivity)]
    with h hh β hm t ht hu
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (hh β hm t ht hu)
  refine ⟨fold_of_overlap (Pair.unit β ρ w h t) he h₁,
    calibrated _ vacuum_unit ?_⟩
  rw [norm_inner_symm]
  exact h₂.le

theorem loss (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h t : ℝ) :
    (1-effect (Pair.state β ρ w h t)) (clock β ρ w h t vacuum) = 0 ∧
    ‖effect (Pair.state β ρ w h t) (clock β ρ w h t vacuum)‖^2 = 1 := by
  have hl : effect (Pair.state β ρ w h t) (clock β ρ w h t vacuum) =
      effect (Pair.state β ρ w h t) (raw vacuum (Pair.state β ρ w h t) vacuum) := by
    rw [clock_vacuum,raw_late (Pair.unit β ρ w h t),effect_apply,
      inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,vacuum_unit,Pair.unit]
  refine ⟨completion_early vacuum_unit (Pair.unit β ρ w h t) hl,?_⟩
  rw [hl,raw_late (Pair.unit β ρ w h t),inner_self_eq_norm_sq_to_K,vacuum_unit]
  rw [norm_smul,Pair.unit]
  simp

#print axioms alternatives
#print axioms loss

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
