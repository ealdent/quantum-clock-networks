import TorusCanonicalShearGateResponse

/-! # The strength in the output state is selected by the shear -/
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


theorem scale_kick (B : WaveOp) (l e : ℝ) :
    kick l ((e:ℂ) • B) = kick (l*e) B := by
  rw [kick,kick,smul_smul,Complex.ofReal_mul,mul_assoc]

theorem scale_le {l e : ℝ} (hl : |l| ≤ C) (he : |e| ≤ 1) : |l*e| ≤ C := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans ((mul_one _).le.trans hl)

theorem stage (B : WaveOp) (hK : IsCompact K) (C : ℝ) :
    ∃ D : Set Fock.Space, IsCompact D ∧
      ∀ x ∈ K, ∀ l : ℝ, |l| ≤ C → kick l B x ∈ D := by
  have hc : Continuous (fun r : ℝ => kick r B) :=
    continuous_iff_continuousAt.mpr fun r =>
      (ADM.Slice.GroupLaw.phase_deriv B r).continuousAt
  exact ⟨_,((isCompact_Icc (a:= -C) (b:= C)).prod hK).image
    ((hc.comp continuous_fst).clm_apply continuous_snd),
    fun x hx l hl => ⟨(l,x),⟨abs_le.mp hl,hx⟩,rfl⟩⟩

/-- No commutativity of the evolved meter with the launch generator is required.
Only the bounded generator is encoded, then the actual coupled gate is exponentiated. -/
theorem Response.transfer (f : Response J R a ρ j p T Y d) {B : WaveOp}
    (hb : IsSelfAdjoint B) (C : ℝ) (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → ∀ x ∈ K,
      ∀ l : ℝ, |l| ≤ C →
      ‖kick l (jointOp J R L (Y h t) B) (pre J R a ρ j p h x) -
        pre J R a ρ j p h (kick (l*d t) B x)‖ < δ := by
  let η := δ / (|C|+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨D,hD,hstage⟩ := stage B hK C
  filter_upwards [f.generator B hD hη] with L hL
  filter_upwards [hL] with h hh t ht x hx l hl
  rw [← scale_kick]
  refine (Kick.bound ((d t:ℂ) • B) (jointOp_sa (L:=L) (J:=J) (R:=R) (f.sa h t) hb)
      (pre J R a ρ j p h) x (ε:=η) hl ?_).trans_lt ?_
  · intro r hr
    rw [scale_kick,ContinuousLinearMap.smul_apply]
    exact (hh t ht _ (hstage x hx _ (scale_le hr (f.range t ht)))).le
  · have he : η * (|C|+1) = δ := div_mul_cancel₀ _ (by positivity)
    exact (mul_lt_mul_of_pos_left
      ((hl.trans (le_abs_self C)).trans_lt (lt_add_one _)) hη).trans_eq he

#print axioms Response.transfer
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
