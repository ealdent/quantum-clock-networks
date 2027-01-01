import TorusCanonicalShearGateRicci

/-! # The same, calibration-free parity mixer and analyzer for a continuum of unknown kicks -/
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

variable {A B : Wire} {b : ℝ → Surface.Trial}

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

open Counter (Ray Mirrored rise)
variable (r : Mirrored u a j p T ε₁ ε₂ γ₁ γ₂)
  (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
  (ρ : TorusQuantum.Width) (J : Reserve E) (R : ℕ) (hm : Tendsto M atTop atTop)
  (g : Valid U) (m : Mark)

def optic (j : Fin 5) := plain (mirror_unit j)

theorem mirror_switch (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ)
    (J : Reserve E) (R : ℕ) (x : Fock.Space) :
    mirror j (pre J R a ρ j p h x) = pre J R a ρ j (-p) h x := by
  rw [pre_apply,pre_apply,← ContinuousLinearMap.mul_apply,mirror_pulse,
    ContinuousLinearMap.mul_apply,mirror_physical]

include r w hb β in
theorem opposite_input (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ K, ‖x‖ = 1 →
      ‖⟪pre J R a ρ j p h x,pre J R a ρ j (-p) h x⟫_ℂ‖ ≤ δ := by
  let t := T
  have ht := r.positive.duration
  have h₁ : |t| ≤ T := (abs_of_pos ht).le
  let d := pointer u a γ₁ j t
  let e := pointer u a γ₂ j t
  have hg : 0 < |d-e| :=
    (mul_pos r.rate (abs_pos.mpr ht.ne')).trans_le (r.gap t h₁)
  let η := |d-e| * δ / 2
  have hη : 0 < η := by unfold η;positivity
  filter_upwards [r.positive.compact w hb β ρ J R hK hη,
    r.reflected.compact w hb β ρ J R hK hη] with h ha hc x hx hx'
  have hz := Pair.Central.cross_bound (sampleAt_sa w β ρ j h t)
    (Commute.one_right _) (((pre J R a ρ j p h).norm_map x).trans hx')
    (((pre J R a ρ j (-p) h).norm_map x).trans hx') d e
  rw [ContinuousLinearMap.one_apply] at hz
  have hu : ‖(1:End)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [ContinuousLinearMap.one_apply,one_mul]
  apply (mul_le_mul_iff_right₀ hg).mp
  refine hz.trans ((mul_le_of_le_one_left (by positivity) hu).trans ?_)
  exact (add_lt_add (ha t h₁ x hx) (hc t h₁ x hx)).le.trans_eq
    (by unfold η;ring)


#print axioms mirror_switch
#print axioms opposite_input
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
