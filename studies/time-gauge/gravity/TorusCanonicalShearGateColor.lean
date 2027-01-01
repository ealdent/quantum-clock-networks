import TorusCanonicalShearGateResolved

/-! # A signed phase record absent on both incoherent arms -/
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

open Successive (fork_plus fork_minus)
variable {Z : Device} {v v' : Port}

variable {z : ℂ} {d₁ d₂ : ℝ}

theorem phase_i (d e : ℝ) :
    fringeValue d e Complex.I = (1+Real.sin (d-e))/2 := by
  have h : (⟪phase d,Complex.I * phase e⟫_ℂ).re = Real.sin (d-e) := by
    rw [RCLike.inner_apply]
    change (Complex.I * phase e * star (phase d)).re = _
    rw [mul_assoc,phase_star,← phase_add,← sub_eq_add_neg,Complex.I_mul_re,
      phase,← Complex.cos_add_sin_I,← Complex.ofReal_cos,
      ← Complex.ofReal_sin,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,
      Complex.ofReal_re,zero_add,← Real.sin_neg,neg_sub]
  rw [fringeValue,norm_div,Complex.norm_ofNat,div_pow,norm_add_sq (𝕜:=ℂ),
    norm_mul,Complex.norm_I,phase_norm,phase_norm,RCLike.re_to_complex,h]
  ring

theorem signed_phase (d e : ℝ) :
    parityLaw (-Real.sin d) (-Real.sin e) Complex.I =
      1/2 - Real.sin (Real.sin d-Real.sin e)/4 := by
  rw [parityLaw,phase_i,phase_i,sub_self,Real.sin_zero,neg_sub_neg,← neg_sub (Real.sin d) (Real.sin e),Real.sin_neg]
  ring

theorem signed_gap (hd : |d₁| ≤ 1/4) (he : |d₂| ≤ 1/4) :
    3/16 * |d₁-d₂| ≤ |parityLaw (-Real.sin d₁) (-Real.sin d₂) Complex.I - 1/2| := by
  have h : |(Real.sin d₁-Real.sin d₂)/2| ≤ 1/4 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [abs_sub (Real.sin d₁) (Real.sin d₂),Real.abs_sin_le_abs.trans hd,
      Real.abs_sin_le_abs.trans he]
  have h₀ := response_gap h (show |(0:ℝ)| ≤ 1/4 by norm_num)
  rw [click,click,one_mul,one_mul,mul_zero,Real.sin_zero,sub_zero,
    show 2*((Real.sin d₁-Real.sin d₂)/2) = Real.sin d₁-Real.sin d₂ by ring,
    ← sub_div,add_zero,add_sub_cancel_left,abs_div,abs_div] at h₀
  rw [signed_phase,sub_right_comm,sub_self,zero_sub,abs_neg,abs_div]
  norm_num at h₀ ⊢
  linarith only [h₀,Regraph.sin_gap hd he,abs_nonneg (d₁-d₂)]

#print axioms signed_phase
#print axioms signed_gap
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
