import TorusCanonicalShearGateBridge

/-! # A bound on the whole symmetrized generator on compact code sets -/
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


/-- The sample is an operator; the real function is its calibration only in
the limiting theorem. -/
structure Response (J : Reserve E) (R : ℕ) (a : ℝ) (ρ : TorusQuantum.Width)
    (j : Fin 5) (p T : ℝ) (Y : ℝ → ℝ → End) (d : ℝ → ℝ) : Prop where
  sa : ∀ h t, IsSelfAdjoint (Y h t)
  bound : ∀ h t, ‖Y h t‖ ≤ 1
  range : ∀ t, |t| ≤ T → |d t| ≤ 1
  tracks : ∀ {K : Set Fock.Space} {δ : ℝ}, IsCompact K → 0 < δ →
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → ∀ x ∈ K,
      ‖Y h t (pre J R a ρ j p h x) - (d t:ℂ) • pre J R a ρ j p h x‖ < δ

theorem response (q : Launch u a j p T ε γ) (w : Window u a)
    (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (J : Reserve E) (R : ℕ) :
    Response J R a ρ j p T (sampleAt w β ρ j) (pointer u a γ j) where
  sa := sampleAt_sa w β ρ j
  bound := sampleAt_norm w β ρ j
  range _ ht := (ADM.Slice.Branch.pointer_bound q w ht).trans (by norm_num)
  tracks := sampleAt_compact q w hb β ρ J R

theorem standard :
    Response J R a ρ j p T (fun _ _ => 1) (fun _ => 1) where
  sa _ _ := IsSelfAdjoint.one End
  bound _ _ := (1:End).opNorm_le_bound zero_le_one (fun x => by rw [ContinuousLinearMap.one_apply,one_mul])
  range _ _ := by simp
  tracks {_ _} _ hδ := by
    filter_upwards with h t _ x _
    simpa using hδ

def jointOp (J : Reserve E) (R : ℕ) (L : Marks) (Y : End) (B : WaveOp) : End :=
  jordan Y (carrierOp J R L B).val

theorem jointOp_sa {L : Marks} {Y : End} {B : WaveOp} (hy : IsSelfAdjoint Y) (hb : IsSelfAdjoint B) :
    IsSelfAdjoint (jointOp J R L Y B) :=
  jordan_sa hy (carrierOp_self J R L B hb)

theorem Response.generator (f : Response J R a ρ j p T Y d) (B : WaveOp)
    (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → ∀ x ∈ K,
      ‖jointOp J R L (Y h t) B (pre J R a ρ j p h x) -
        pre J R a ρ j p h ((d t:ℂ) • B x)‖ < δ := by
  let η := δ / (2+‖B‖)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [carrierOp_limit B hK hη] with L hL
  filter_upwards [f.tracks hK hη,f.tracks (hK.image B.continuous) hη]
    with h h₁ h₂ t ht x hx
  rw [map_smul]
  let D := carrierOp J R L B
  refine (jordan_error (Y h t) D.val (f.bound h t) (f.range t ht)
    (pre J R a ρ j p h x) (pre J R a ρ j p h (B x))).trans_lt ?_
  rw [pre_error]
  have hu : (2+‖B‖)*η = δ := mul_div_cancel₀ _ (by positivity)
  have h₃ := mul_le_mul (carrierOp_norm J R L B) (h₁ t ht x hx).le
    (norm_nonneg _) (norm_nonneg B)
  exact (add_lt_add_of_lt_of_le (add_lt_add (hL J R x hx) (h₂ t ht (B x)
    (mem_image_of_mem _ hx))) h₃).trans_eq (by linarith only [hu])

#print axioms response
#print axioms standard
#print axioms Response.generator
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
