import TorusCanonicalShearGateDigitEcho
import SliceBranchCoherentClock

/-! # Coherent histories with no branch label in the radiation -/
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


def pair (x y : ↥neutral) (z : ℂ) : ↥neutral :=
  normalized (cat x (align x y • y) z)

theorem pair_orthogonal (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪pair x y 1,pair x y (-1)⟫_ℂ = 0 := by
  rw [pair,pair,cat,cat,mul_one,mul_neg_one,neg_smul,← sub_eq_add_neg,
    ← smul_add,← smul_sub]
  rw [show half = ADM.Slice.Branch.Coherent.halfAmplitude by rfl,
    ADM.Slice.Branch.Coherent.half_scale,ADM.Slice.Branch.Coherent.half_scale]
  exact align_orthogonal hx hy

theorem renormalize (hx : ‖x‖ = 1) (hy : ‖y-x‖ ≤ δ) (he : δ < 1) :
    ‖normalized y‖ = 1 ∧ ‖normalized y - x‖ ≤ 2*δ := by
  have h : y ≠ 0 := by
    rintro rfl
    rw [zero_sub,norm_neg,hx] at hy
    exact he.not_ge hy
  have hd := (abs_norm_sub_norm_le y x).trans hy
  have hn := normalized_unit h
  refine ⟨hn,(norm_sub_le_norm_sub_add_norm_sub _ y _).trans ?_⟩
  have eq : (‖y‖:ℂ) • normalized y = y := by
    rw [normalized,smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr h)),one_smul]
  rw [show normalized y-y = ((1:ℂ)-(‖y‖:ℂ)) • normalized y by
    rw [sub_smul,one_smul,eq],norm_smul,hn,mul_one,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,two_mul]
  rw [hx] at hd
  exact add_le_add hd hy

/-- The orthogonal vector is only an estimate. The preparations use the two
unaltered launch vectors directly. -/
theorem surrogate (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ho : ‖⟪x,y⟫_ℂ‖ ≤ δ) (he : δ < 1/2) :
    ∃ z : ↥neutral, ‖z‖ = 1 ∧ ⟪x,z⟫_ℂ = 0 ∧ ‖z-align x y • y‖ ≤ 2*δ ∧
      ∀ θ : ℂ, ‖θ‖ = 1 → ‖pair x y θ‖ = 1 ∧
        ‖pair x y θ - cat x z θ‖ ≤ 4*δ := by
  let v := align x y • y
  let u := v - ⟪x,v⟫_ℂ • x
  have hv : ‖v‖ = 1 := by unfold v;rw [norm_smul,align_unit,hy,mul_one]
  have hk : ‖u-v‖ ≤ δ := by
    unfold u
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,hx,mul_one]
    unfold v
    rw [inner_smul_right,norm_mul,align_unit,one_mul]
    exact ho
  obtain ⟨hz,hm⟩ := renormalize hv hk (by linarith)
  have hi : ⟪x,normalized u⟫_ℂ = 0 := by
    rw [normalized,inner_smul_right]
    suffices ⟪x,u⟫_ℂ = 0 by rw [this,mul_zero]
    rw [show u = v - ⟪x,v⟫_ℂ • x by rfl,inner_sub_right,inner_smul_right,inner_smul_right,
      inner_self_eq_norm_sq_to_K,hx,RCLike.ofReal_one,one_pow,mul_one,sub_self]
  refine ⟨normalized u,hz,hi,hm,fun θ hθ => ?_⟩
  have hq : ‖cat x v θ - cat x (normalized u) θ‖ ≤ 2*δ := by
    rw [cat,cat,add_sub_add_left_eq_sub,← smul_sub,norm_smul,norm_mul,hθ,mul_one,
      norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [half_norm])).trans hm
  obtain ⟨h₁,h₂⟩ := renormalize (cat_norm hx hz hi hθ) hq (by linarith)
  exact ⟨h₁,h₂.trans (by linarith [(norm_nonneg _).trans ho])⟩

#print axioms pair_orthogonal
#print axioms surrogate
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
