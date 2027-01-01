import TorusCanonicalShearGateEinstein

/-! # Feeding an arbitrary supported wave generator from the shear operator -/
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


theorem supported_meter {A : Finset Site} {B : End} (hb : Supported A B)
    (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h : ℝ) :
    Commute (Readout.meter a ρ j h) B := by
  let Y := (Readout.detector a ρ j).dilate (Real.sqrt h)
  obtain ⟨F,hF,f⟩ := hb
  have e : Commute Y.op F := by
    apply SlotAlgebra.commute (fun k => Sum.inl j ≠ k)
    · intro k hk n m
      refine Fluct.E_commutes (C:=Y.toProbe) ?_ n m
      intro z b
      change TorusAtlas.Clip.single 1 ((a⁻¹ • shearX ρ)
        (Real.sqrt h • Function.update z k b (.inl j))) = _
      rw [Function.update_of_ne hk];rfl
    · intro k hk
      obtain rfl := not_not.mp hk
      exact f _ (fun i _ b h => by cases h)
  change Y.act * B = B * Y.act
  apply ContinuousLinearMap.ext; intro x; apply Subtype.ext
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hF]
  change Y.op (B x).val = F (Y.op x.val)
  rw [hF]
  exact DFunLike.congr_fun e.eq x.val

theorem instrument_meter (B : instruments) (a : ℝ) (ρ : TorusQuantum.Width)
    (j : Fin 5) (h : ℝ) : Commute (Readout.meter a ρ j h) B.val := by
  obtain ⟨_,hB,_⟩ := mem_instruments.mp B.property
  exact supported_meter hB a ρ j h

/-- This is an interaction exponential on the same physical Hilbert space. -/
def feed (Y B : End) (l : ℝ) := kick l (B*Y)

variable {Y B : End}

theorem feed_sa (hy : IsSelfAdjoint Y) (hb : IsSelfAdjoint B) (hc : Commute Y B) :
    IsSelfAdjoint (B*Y) := by
  change star (B*Y) = _
  rw [star_mul B Y,hy.star_eq,hb.star_eq,hc.eq]

theorem feed_unit (hy : IsSelfAdjoint Y) (hb : IsSelfAdjoint B) (hc : Commute Y B)
    (l : ℝ) : feed Y B l ∈ unitary End :=
  kick_unitary l (feed_sa hy hb hc)

theorem scalar_kick (B : End) (l d : ℝ) :
    kick l ((d:ℂ) • B) = kick (l*d) B := by
  rw [kick,kick,smul_smul,Complex.ofReal_mul,mul_assoc]

theorem unchanged (hy : IsSelfAdjoint Y) (hb : IsSelfAdjoint B) (hc : Commute Y B)
    (l d : ℝ) (x : ↥neutral) :
    ‖Y (feed Y B l x) - (d:ℂ) • feed Y B l x‖ = ‖Y x - (d:ℂ) • x‖ := by
  have h : Y * (B*Y) = B*Y * Y := by rw [← mul_assoc,hc.eq]
  rw [feed,← ContinuousLinearMap.mul_apply Y,kick_intertwine l h,
    ContinuousLinearMap.mul_apply,← map_smul,← map_sub,
    ADM.Slice.kick_norm _ (feed_sa hy hb hc)]

theorem feed_error (hy : IsSelfAdjoint Y) (hb : IsSelfAdjoint B) (hc : Commute Y B)
    (l d : ℝ) (x : ↥neutral) :
    ‖feed Y B l x - kick (l*d) B x‖ ≤
      (‖B‖*|l|)*‖Y x - (d:ℂ) • x‖ := by
  rw [feed,← scalar_kick, mul_right_comm ‖B‖ |l|]
  refine Kick.bound ((d:ℂ) • B) (feed_sa hy hb hc)
    (LinearIsometryEquiv.refl ℂ ↥neutral).toLinearIsometry x
    (ε:=‖B‖ * ‖Y x - (d:ℂ) • x‖) (le_refl |l|) ?_
  intro r _
  let D := kick r ((d:ℂ) • B)
  have hD : Commute Y D := by
    rw [show D = kick r ((d:ℂ) • B) from rfl,scalar_kick]
    exact kick_intertwine _ hc.eq
  have hN (z : ↥neutral) : ‖D z‖ = ‖z‖ := by
    unfold D;rw [scalar_kick,ADM.Slice.kick_norm _ hb]
  change ‖(B*Y) (D x) - (d:ℂ) • B (D x)‖ ≤ _
  rw [ContinuousLinearMap.mul_apply,← map_smul,← map_sub,
    ← ContinuousLinearMap.mul_apply Y,hD.eq,ContinuousLinearMap.mul_apply,
    ← map_smul D,← map_sub D]
  exact (B.le_opNorm _).trans_eq (by rw [hN])

#print axioms supported_meter
#print axioms unchanged
#print axioms feed_error
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
