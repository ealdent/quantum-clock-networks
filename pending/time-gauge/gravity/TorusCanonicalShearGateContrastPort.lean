import TorusCanonicalShearGatePhasePort

/-! # Phase-sensitive contrast in a physical commutator loop -/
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


theorem phase_contrast (d e : ℝ) :
    ‖(phase d + (1:ℂ)*phase e)/2‖^2 - ‖(phase d + (-1:ℂ)*phase e)/2‖^2 =
      Real.cos (d-e) := by
  have h : (⟪phase d,phase e⟫_ℂ).re = Real.cos (d-e) := by
    rw [RCLike.inner_apply]
    change (phase e * star (phase d)).re = _
    rw [phase_star,← phase_add,← sub_eq_add_neg,← Real.cos_neg,neg_sub,phase,
      ← Complex.cos_add_sin_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    rw [Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,Complex.ofReal_re,neg_zero,add_zero]
  rw [one_mul,neg_one_mul,← sub_eq_add_neg,norm_div,norm_div,Complex.norm_ofNat,
    div_pow,div_pow,norm_add_sq (𝕜:=ℂ),norm_sub_sq (𝕜:=ℂ),RCLike.re_to_complex,h]
  ring

theorem contrast_error (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫_ℂ = 0)
    (hu : W ∈ unitary End) (hd : ‖W x - phase d₁ • x‖ < δ)
    (he : ‖W y - phase d₂ • y‖ < δ) :
    |contrast x y W - Real.cos (d₁-d₂)| ≤ 8*δ := by
  have h₁ := bright_error hx hy ho hu hd he (norm_one : ‖(1:ℂ)‖ = 1)
  have h₂ := bright_error hx hy ho hu hd he (show ‖(-1:ℂ)‖ = 1 by simp)
  rw [contrast,← phase_contrast]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

theorem contrast_one (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫_ℂ = 0) :
    contrast x y 1 = 1 := by
  have h (z : ℂ) : bright x y 1 z = ‖(phase 0 + z*phase 0)/2‖^2 := by
    rw [bright_eq hx hy ho,← bright_ideal hx hy ho,ContinuousLinearMap.one_apply,
      phase_zero,one_smul,one_smul]
  rw [contrast,h,h,phase_contrast,sub_self,Real.cos_zero]

#print axioms contrast_error
#print axioms contrast_one
end Regraph
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
