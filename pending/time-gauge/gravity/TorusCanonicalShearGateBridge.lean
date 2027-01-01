import TorusCanonicalShearGateCompact
import TorusCanonicalKickBase

/-! # A bounded Hermitian coupling of the sampled shear to a neutral wave generator -/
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


abbrev WaveOp := Fock.Space →L[ℂ] Fock.Space
abbrev Marks := Finset (Multiset WaveMode)

theorem pulse_commutes (B : instruments) (a : ℝ) (ρ : TorusQuantum.Width)
    (j : Fin 5) (h p : ℝ) : Commute B.val (pulse a ρ j h p) := by
  rw [pulse_eq_kick]
  exact ADM.Slice.kick_intertwine _ (instrument_meter B a ρ j h).symm.eq

theorem pre_error (J : Reserve E) (R : ℕ) (a : ℝ) (ρ : TorusQuantum.Width)
    (j : Fin 5) (p h : ℝ) (D : instruments) (x y : Fock.Space) :
    ‖D.val (pre J R a ρ j p h x) - pre J R a ρ j p h y‖ =
      ‖D.val (J.physical R x) - J.physical R y‖ := by
  rw [pre_apply,pre_apply,← ContinuousLinearMap.mul_apply,
    (pulse_commutes D a ρ j h p).eq,ContinuousLinearMap.mul_apply,← map_sub,pulse_norm]

def jordan (Y B : End) : End := (1/2:ℂ) • (Y*B + B*Y)

theorem jordan_sa {Y B : End} (hy : IsSelfAdjoint Y) (hb : IsSelfAdjoint B) :
    IsSelfAdjoint (jordan Y B) := by
  change star (jordan Y B) = _
  rw [jordan,star_smul,star_add (Y*B) (B*Y),star_mul Y B,star_mul B Y,hy.star_eq,hb.star_eq,
    add_comm (B*Y),star_div₀,star_one,star_ofNat]

theorem jordan_error (Y B : End) (hy : ‖Y‖ ≤ 1) {d : ℝ} (hd : |d| ≤ 1)
    (x y : ↥neutral) :
    ‖jordan Y B x - (d:ℂ) • y‖ ≤ ‖B x - y‖ + ‖Y y - (d:ℂ) • y‖ +
      ‖B‖ * ‖Y x - (d:ℂ) • x‖ := by
  have h₁ : ‖Y (B x) - (d:ℂ) • y‖ ≤ ‖B x - y‖ + ‖Y y - (d:ℂ) • y‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Y y) _).trans (add_le_add ?_ le_rfl)
    rw [← map_sub]
    exact (Y.le_of_opNorm_le hy _).trans_eq (one_mul _)
  have h₂ : ‖B (Y x) - (d:ℂ) • y‖ ≤ ‖B‖ * ‖Y x - (d:ℂ) • x‖ + ‖B x - y‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((d:ℂ) • B x) _).trans (add_le_add ?_ ?_)
    · rw [← map_smul,← map_sub]
      exact B.le_opNorm _
    · rw [← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans_eq (one_mul _)
  have he : jordan Y B x - (d:ℂ) • y =
      (1/2:ℂ) • ((Y (B x) - (d:ℂ) • y) + (B (Y x) - (d:ℂ) • y)) := by
    simp only [jordan,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.mul_apply]
    module
  rw [he,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ h₂))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  linarith only [norm_nonneg (Y y - (d:ℂ) • y),
    mul_nonneg (norm_nonneg B) (norm_nonneg (Y x - (d:ℂ) • x))]

#print axioms jordan_sa
#print axioms jordan_error
#print axioms pre_error
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
