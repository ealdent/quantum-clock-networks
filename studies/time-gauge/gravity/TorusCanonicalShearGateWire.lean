import TorusCanonicalShearGateTranslate
import TorusCanonicalShearGateRegraph

/-! # Sequential control on the same evolving spacetime -/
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

abbrev Wire := ℕ → Marks → ℝ → ℝ → End


/-- The order of limits is the number cutoff, then the finite alphabet,
then the physical semiclassical limit. No inverse of the code is required. -/
structure Realizes (J : Reserve E) (R : ℕ) (a : ℝ) (ρ : TorusQuantum.Width)
    (j : Fin 5) (p T : ℝ) (U : Wire) (A : ℝ → WaveOp) : Prop where
  gate : ∀ n L h t, U n L h t ∈ unitary End
  images : ∀ {K : Set Fock.Space}, IsCompact K →
    ∃ D : Set Fock.Space, IsCompact D ∧ ∀ t, |t| ≤ T → ∀ x ∈ K, A t x ∈ D
  limit : ∀ {K : Set Fock.Space} {δ : ℝ}, IsCompact K → 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ t : ℝ, |t| ≤ T → ∀ x ∈ K,
      ‖U n L h t (pre J R a ρ j p h x) - pre J R a ρ j p h (A t x)‖ < δ

theorem Realizes.chain {U V : Wire} {A B : ℝ → WaveOp}
    (f : Realizes J R a ρ j p T U A) (g : Realizes J R a ρ j p T V B) :
    Realizes J R a ρ j p T (fun n L h t => U n L h t * V n L h t)
      (fun t => A t * B t) where
  gate n L h t := (unitary End).mul_mem (f.gate n L h t) (g.gate n L h t)
  images {_} hK := by
    obtain ⟨D,hD,hg⟩ := g.images hK
    obtain ⟨W,hW,hf⟩ := f.images hD
    exact ⟨W,hW,fun t ht x hx => hf t ht _ (hg t ht x hx)⟩
  limit {_ δ} hK hδ := by
    obtain ⟨D,hD,hg⟩ := g.images hK
    filter_upwards [f.limit hD (half_pos hδ),g.limit hK (half_pos hδ)] with n h₁ h₂
    filter_upwards [h₁,h₂] with L h₃ h₄
    filter_upwards [h₃,h₄] with h ho hi t ht x hx
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (U n L h t (pre J R a ρ j p h (B t x))) _).trans_lt ?_
    rw [← map_sub,apply_norm (f.gate n L h t)]
    exact (add_lt_add (hi t ht x hx) (ho t ht _ (hg t ht x hx))).trans_eq (add_halves δ)

def ray (J : Reserve E) (R : ℕ) (Y : ℝ → ℝ → End) (b : Source) (l : ℝ) : Wire :=
  fun n L h t => send J R n L (Y h t) b l

theorem Response.ray (f : Response J R a ρ j p T Y d) (b : Source) (l : ℝ) :
    Realizes J R a ρ j p T (ShearGate.ray J R Y b l) (fun t => b.ideal (l*d t)) where
  gate n L h t := send_unit _ _ n L (f.sa h t) b l
  images {_} hK := by
    have hD := ((isCompact_Icc (a:= -|l|) (b:= |l|)).prod hK).image b.ideal_joint
    exact ⟨_,hD,fun t ht x hx =>
      ⟨(l*d t,x),⟨abs_le.mp (scale_le le_rfl (f.range t ht)),hx⟩,rfl⟩⟩
  limit {_ _} hK hδ := by
    filter_upwards [f.sends b |l| hK hδ] with n hn
    filter_upwards [hn] with L hL
    filter_upwards [hL] with h hh t ht x hx
    exact hh t ht x hx l le_rfl

def retime (J : Reserve E) (R : ℕ) (M : ℕ → Marks) (Y : ℝ → ℝ → End) (l : ℝ) : Wire :=
  fun n L h t => advance J R (M n) L (Y h t) l

theorem Response.retime (f : Response J R a ρ j p T Y d) {M : ℕ → Marks}
    (hm : Tendsto M atTop atTop) (l : ℝ) :
    Realizes J R a ρ j p T (ShearGate.retime J R M Y l) (fun t => Fock.flow (l*d t)) where
  gate n L h t := advance_unit _ _ (M n) L (f.sa h t) l
  images {_} hK := by
    have hD := ((isCompact_Icc (a:= -|l|) (b:= |l|)).prod hK).image Fock.flow_law.joint
    exact ⟨_,hD,fun t ht x hx =>
      ⟨(l*d t,x),⟨abs_le.mp (scale_le le_rfl (f.range t ht)),hx⟩,rfl⟩⟩
  limit {_ _} hK hδ := by
    filter_upwards [hm.eventually (f.translates |l| hK hδ)] with n hn
    filter_upwards [hn] with L hL
    filter_upwards [hL] with h hh t ht x hx
    exact hh t ht x hx l le_rfl

#print axioms Realizes.chain
#print axioms Response.ray
#print axioms Response.retime
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
