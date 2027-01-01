import TorusCanonicalShearGateBalanced

/-! # Same probes for every launch phase and the decohered ensemble -/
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

open Regraph (Mark Datum Valid period quadrature records)
variable {U : Datum}
variable (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
  (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
  (ρ : TorusQuantum.Width) (J : Reserve E) (R : ℕ) (hm : Tendsto M atTop atTop)
  (g : Valid U) (m : Mark)

/-- One fixed pair of experiments. The order test itself does not depend on b.
The final observable depends on the sum b of the two preparation kicks only. -/
structure Resolved (D Z : Device) (x y : ↥neutral) (d e δ : ℝ) : Prop where
  gate : D ∈ unitary Device
  physical : IsStarProjection (fork Z 0)
  first : ‖x‖ = 1
  second : ‖y‖ = 1
  states : ∀ z : ℂ, ‖z‖ = 1 → ‖state x y z‖ = 1
  orth : ⟪state x y 1,state x y (-1)⟫_ℂ = 0
  before : score 1 Z (state x y 1) = 1 ∧ score 1 Z (state x y (-1)) = 0
  phase : state x y Complex.I = cat x y Complex.I
  baseline : score 1 Z (cat x y Complex.I) = (score 1 Z x+score 1 Z y)/2
  report₁ : |yes D x-Regraph.response d| < δ
  report₂ : |yes D y-Regraph.response e| < δ
  arm₁ : |score D Z x - 1/2| < δ
  arm₂ : |score D Z y - 1/2| < δ
  coherent : ∀ z : ℂ, ‖z‖ = 1 →
    |score D Z (state x y z) - parityLaw (-Real.sin d) (-Real.sin e) z| < δ

theorem resolved_of {Q : End} (hQ : Q ∈ unitary End) (hQ' : Q*Q = 1)
    (hD : D ∈ unitary Device) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hs : Q x = y) (ht : Q y = x)
    (hxy : ‖⟪x,y⟫_ℂ‖ ≤ e) (he : e < 1) (he' : 6*e < δ)
    {d₁ d₂ : ℝ} (h₁ : ‖D (start x)-phase (-Real.sin d₁) • start x‖ ≤ e)
    (h₂ : ‖D (start y)-phase (-Real.sin d₂) • start y‖ ≤ e)
    (hr : |yes D x-Regraph.response d₁| < δ) (ht' : |yes D y-Regraph.response d₂| < δ) :
    Resolved D (plain hQ) x y d₁ d₂ δ := by
  have hp : 3*e < δ := by linarith only [(norm_nonneg _).trans hxy,he']
  have hxy' : ‖⟪y,x⟫_ℂ‖ ≤ e := by rw [norm_inner_symm];exact hxy
  refine ⟨hD,plus_projective (plain_sim hQ).unit (plain_square hQ hQ'),hx,hy,
    fun _ => state_unit hx hy hxy he,state_orthogonal hQ hs ht,
    state_initial hQ hs ht (state_unit hx hy hxy he norm_one),?_,
    balanced_initial hQ hs ht,hr,ht',(pass_branch hD hQ hx hy hxy hs h₁).trans_lt hp,
    (pass_branch hD hQ hy hx hxy' ht h₂).trans_lt hp,fun _ hz =>
      (score_accuracy hD hQ hx hy hxy he hs ht h₁ h₂ hz).trans_lt he'⟩
  rw [state,normalized,balanced_unit hx hy (exchange_real hQ hs ht),Complex.ofReal_one,
    inv_one,one_smul]

#print axioms resolved_of
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
