import TorusCanonicalShearGateBack

/-! # Coherent response and reciprocal action on the marked shear -/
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

structure Recoil (D : Device) (j : Fin 5) (x : ↥neutral) (δ : ℝ) : Prop where
  gate : D ∈ unitary Device
  prepare : mixer (mirror j) ∈ unitary End
  homogeneous : IsStarProjection (fork (optic j) 0)
  unit : ‖x‖ = 1
  launched : ‖mixer (mirror j) x‖ = 1
  first : δ/4 < |yes D x - yes D (mirror j x)|
  before : ∀ r : ℝ, score 1 (optic j) (mixer (mirror j) x) =
    blend 1 (optic j) x (mirror j x) r
  after : ∀ r ∈ Icc (0:ℝ) 1, δ/8 <
    |score D (optic j) (mixer (mirror j) x) - blend D (optic j) x (mirror j x) r|
  change : δ/8 < |score D (optic j) (mixer (mirror j) x) -
    score 1 (optic j) (mixer (mirror j) x)|
  defect : δ/8 < ‖(fork (optic j) 0*D - D*fork (optic j) 0)
    (start (mixer (mirror j) x))‖

private theorem diverge {a b a' b' η σ : ℝ}
    (h : σ + 2*η < |a-b|) (ha : |a'-a| < η) (hb : |b'-b| < η) :
    σ < |a'-b'| := by
  have h₁ := abs_sub_le a a' b
  have h₂ := abs_sub_le a' b' b
  rw [abs_sub_comm a a'] at h₁
  linarith only [h₁,h₂,h,ha,hb]

theorem Resolved.recoil {d₁ d₂ η : ℝ} (hs : Q x = y) (hQ : Q = mirror j)
    (f : Resolved D (optic j) x y d₁ d₂ η)
    (hx : ‖⟪x,y⟫_ℂ‖ ≤ η) (h₁ : |d₁| ≤ 1/4) (h₂ : |d₂| ≤ 1/4)
    (hg : δ ≤ |d₁-d₂|) (he : 0 < η) (hh : η ≤ δ/64) : Recoil D j x δ := by
  subst Q
  have ht : mirror j y = x := by
    rw [← hs,← ContinuousLinearMap.mul_apply,mirror_sq];rfl
  have hk := f.coherent _ Complex.norm_I
  have hu := f.states _ Complex.norm_I
  rw [f.phase,← mixer_cat hs] at hk hu
  have hb : score 1 (optic j) (mixer (mirror j) x) = score 1 (optic j) x := by
    rw [mixer_cat hs,f.baseline,← show score 1 (optic j) x = score 1 (optic j) y from
      initial_arm (mirror_unit j) hs ht,add_self_div_two]
  have hz : |score 1 (optic j) (mixer (mirror j) x) - 1/2| < η := by
    rw [hb]; exact (initial_gap (mirror_unit j) f.first f.second hx hs).trans_lt (half_lt_self he)
  have hd : δ/8 + 2*η < |parityLaw (-Real.sin d₁) (-Real.sin d₂) Complex.I - 1/2| :=
    lt_of_lt_of_le (by linarith only [hh,he,hg]) (signed_gap h₁ h₂)
  have hc := diverge hd hk hz
  refine ⟨f.gate,mixer_unit (mirror_unit j) (mirror_sq j),f.physical,f.first,hu,?_,?_,?_,hc,
    hc.trans_le (parity_change f.gate (plain_sim (mirror_unit j)).unit hu)⟩
  · rw [hs]
    exact diverge (lt_of_lt_of_le (by linarith only [hh,he,hg]) (Regraph.gap h₁ h₂))
      f.report₁ f.report₂
  · intro r
    rw [hs,hb,blend,← show score 1 (optic j) x = score 1 (optic j) y from
      initial_arm (mirror_unit j) hs ht]
    ring
  · intro r hr
    rw [hs]
    exact diverge hd hk (blend_close hr f.arm₁ f.arm₂)

#print axioms Resolved.recoil
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
