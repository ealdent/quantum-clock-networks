import TorusCanonicalShearGatePrepare

/-! # Distinguishability and disturbance without a geometric lookup table -/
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


theorem probabilities (ν d e : ℝ) :
    click ν d - click ν e =
      Real.cos (ν*(d+e)) * Real.sin (ν*(d-e)) := by
  rw [click,click,show 2*(ν*d) = ν*(d+e)+ν*(d-e) by ring,
    show 2*(ν*e) = ν*(d+e)-ν*(d-e) by ring,Real.sin_add,Real.sin_sub]
  ring

theorem retention_gap (ν d e : ℝ) :
    retained ν d e half half - retained ν d e half (-half) =
      Real.cos (ν*(d-e)) := by
  rw [retained,retained,half_plus,half_minus,half_conj,mul_neg,half_mul]
  norm_num
  ring

theorem diagonal_mix (ν d e : ℝ) :
    (retained ν d e 1 0 + retained ν d e 0 1)/2 = 1/2 := by
  norm_num [retained]

theorem tradeoff (ν d e : ℝ) :
    (click ν d - click ν e)^2 + (Real.cos (ν*(d-e)))^2 ≤ 1 := by
  rw [probabilities,mul_pow]
  have h := Real.sin_sq_add_cos_sq (ν*(d-e))
  have h₁ : (Real.cos (ν*(d+e)))^2 ≤ 1 := by
    linarith only [sq_nonneg (Real.sin (ν*(d+e))),Real.sin_sq_add_cos_sq (ν*(d+e))]
  linarith only [h,mul_le_mul_of_nonneg_right h₁ (sq_nonneg (Real.sin (ν*(d-e))))]

theorem preserved {d e : ℝ} (hd : |d| ≤ 1/4) (he : |e| ≤ 1/4) :
    7/8 ≤ Real.cos (d-e) := by
  have h : |d-e| ≤ 1/2 := (abs_sub _ _).trans (by linarith only [hd,he])
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  linarith only [hs,Real.one_sub_sq_div_two_le_cos (x:=d-e)]

theorem lost {d e : ℝ} (hd : |d| ≤ 1/4) (he : |e| ≤ 1/4) :
    ((7/8)*|d-e|)^2 / 2 ≤ 1 - Real.cos (d-e) := by
  have hh := pow_le_pow_left₀ (by positivity) (response_gap hd he) 2
  rw [sq_abs] at hh
  have ht := tradeoff 1 d e
  rw [one_mul] at ht
  nlinarith only [hh,ht,sq_nonneg (1-Real.cos (d-e))]

#print axioms retention_gap
#print axioms tradeoff
#print axioms preserved
#print axioms lost
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
