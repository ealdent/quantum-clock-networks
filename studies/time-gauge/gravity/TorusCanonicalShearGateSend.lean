import TorusCanonicalShearGateTransfer
import TorusCanonicalSurfaceBorn

/-! # The controlled gravitational coupling converges to a graph Weyl pulse -/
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


def send (J : Reserve E) (R : ℕ) (n : ℕ) (L : Marks)
    (Y : End) (b : Source) (l : ℝ) : End :=
  kick l (jointOp J R L Y (b.field n))

theorem send_unit (J : Reserve E) (R n : ℕ) (L : Marks) {Y : End}
    (hy : IsSelfAdjoint Y) (b : Source) (l : ℝ) :
    send J R n L Y b l ∈ unitary End :=
  kick_unitary l (jointOp_sa hy (b.field_sa n))

theorem Response.sends (f : Response J R a ρ j p T Y d) (b : Source)
    (C : ℝ) (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ t : ℝ, |t| ≤ T → ∀ x ∈ K, ∀ l : ℝ, |l| ≤ C →
      ‖send J R n L (Y h t) b l (pre J R a ρ j p h x) -
        pre J R a ρ j p h (b.ideal (l*d t) x)‖ < δ := by
  filter_upwards [b.cutoff C hK (half_pos hδ)] with n hn
  filter_upwards [f.transfer (b.field_sa n) C hK (half_pos hδ)] with L hL
  filter_upwards [hL] with h hh t ht x hx l hl
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (pre J R a ρ j p h (kick (l*d t) (b.field n) x)) _).trans_lt ?_
  rw [← map_sub (pre J R a ρ j p h),LinearIsometry.norm_map]
  exact (add_lt_add (hh t ht x hx l hl)
    (hn x hx _ (scale_le hl (f.range t ht)))).trans_eq (add_halves δ)

theorem Response.two {Z : ℝ → ℝ → End} {e : ℝ → ℝ} (f : Response J R a ρ j p T Y d)
    (g : Response J R a ρ j p T Z e) (b b' : Source)
    (C : ℝ) (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ t : ℝ, |t| ≤ T → ∀ x ∈ K, ∀ l m : ℝ, |l| ≤ C → |m| ≤ C →
      ‖(send J R n L (Y h t) b l * send J R n L (Z h t) b' m) (pre J R a ρ j p h x) -
        pre J R a ρ j p h ((b.ideal (l*d t) * b'.ideal (m*e t)) x)‖ < δ := by
  have hD := ((isCompact_Icc (a:= -C) (b:=C)).prod hK).image b'.ideal_joint
  filter_upwards [f.sends b C hD (half_pos hδ),g.sends b' C hK (half_pos hδ)] with n h₁ h₂
  filter_upwards [h₁,h₂] with L h₃ h₄
  filter_upwards [h₃,h₄] with h ho hi t ht x hx l m hl hm
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (send J R n L (Y h t) b l
    (pre J R a ρ j p h (b'.ideal (m*e t) x))) _).trans_lt ?_
  rw [← map_sub,apply_norm (send_unit J R n L (f.sa h t) b l)]
  exact (add_lt_add (hi t ht x hx m hm)
    (ho t ht _ ⟨(m*e t,x),⟨abs_le.mp (scale_le hm (g.range t ht)),hx⟩,rfl⟩ l hl)).trans_eq
      (add_halves δ)

#print axioms Response.sends
#print axioms Response.two
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
