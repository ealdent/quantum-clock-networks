import TorusCanonicalShearGateFeed

/-! # A shear-controlled pulse in either time order with an independent wave pulse -/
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


variable {Y B : End} {ζ : ℂ}

theorem order_lipschitz {C : ℝ} {A : End} (hz : ‖ζ‖ = 1)
    (hV : V ∈ unitary End) (x : ↥neutral) (b : Fin 2)
    (h₁ : ‖A (V x) - U (V x)‖ ≤ C) (h₂ : ‖A x - U x‖ ≤ C) :
    ‖arm A V ζ b x - arm U V ζ b x‖ ≤ C := by
  have hw : ‖ζ • V (A x) - ζ • V (U x)‖ ≤ C := by
    rw [← smul_sub,← map_sub,norm_smul,hz,one_mul,apply_norm hV]
    exact h₂
  have hs : (1/2:ℝ)*(C+C) = C := by ring
  rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
  · simp only [Causal.arm_zero,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply]
    rw [← smul_sub,add_sub_add_comm,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ hw))
      (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq hs
  · simp only [Causal.arm_one,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply]
    rw [← smul_sub,sub_sub_sub_comm,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h₁ hw))
      (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq hs

theorem feed_order_error (hy : IsSelfAdjoint Y) (hb : IsSelfAdjoint B)
    (hc : Commute Y B) (hV : V ∈ unitary End) (hv : Commute Y V)
    (l d : ℝ) (hz : ‖ζ‖ = 1) (b : Fin 2) (x : ↥neutral) :
    ‖arm (feed Y B l) V ζ b x - arm (kick (l*d) B) V ζ b x‖ ≤
      (‖B‖*|l|)*‖Y x - (d:ℂ) • x‖ := by
  refine order_lipschitz hz hV x b ?_ (feed_error hy hb hc l d x)
  have he := feed_error hy hb hc l d (V x)
  rwa [← ContinuousLinearMap.mul_apply Y V,hv.eq,ContinuousLinearMap.mul_apply V Y,
    ← map_smul V,← map_sub V,apply_norm hV] at he

theorem arm_contract (hu : U ∈ unitary End) (hv : V ∈ unitary End)
    (hz : ‖ζ‖ = 1) (b : Fin 2) (x : ↥neutral) : ‖arm U V ζ b x‖ ≤ ‖x‖ := by
  have hc : Complete (arm U V ζ) := (order_povm hu hv hz).total
  exact op_contract hc b x

theorem feed_probability (hy : IsSelfAdjoint Y) (hb : IsSelfAdjoint B)
    (hc : Commute Y B) (hV : V ∈ unitary End) (hv : Commute Y V)
    (l d : ℝ) (hz : ‖ζ‖ = 1) (b : Fin 2) {x : ↥neutral} (hx : ‖x‖ = 1) :
    |ev x (Causal.effect (feed Y B l) V ζ b) -
      ev x (Causal.effect (kick (l*d) B) V ζ b)| ≤
      2*((‖B‖*|l|)*‖Y x - (d:ℂ) • x‖) := by
  rw [Causal.born,Causal.born]
  refine (squared_error
    ((arm_contract (feed_unit hy hb hc l) hV hz b x).trans_eq hx)
    ((arm_contract (kick_unitary (l*d) hb) hV hz b x).trans_eq hx)).trans ?_
  exact mul_le_mul_of_nonneg_left (feed_order_error hy hb hc hV hv l d hz b x) (by norm_num)

#print axioms feed_order_error
#print axioms feed_probability
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
