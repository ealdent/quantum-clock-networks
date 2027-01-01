import TorusCanonicalShearGateBalance

/-! # A uniform error bound without a tagged sector -/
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


theorem rotate_error {a : ℝ} {v : ↥neutral} (hP : P ∈ unitary End)
    (hv : ‖v-align x y • y‖ ≤ 2*δ) (h : ‖P y-phase a • y‖ < δ) :
    ‖P v-phase a • v‖ < 5*δ := by
  let z := align x y
  have he : ‖P (z • y)-phase a • z • y‖ < δ := by
    rw [map_smul,smul_comm (phase a),← smul_sub,norm_smul,
      show ‖z‖ = 1 from align_unit _ _,one_mul]
    exact h
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P (z • y)) _).trans_lt ?_
  rw [← map_sub,apply_norm hP]
  refine lt_of_le_of_lt (add_le_add hv
    (norm_sub_le_norm_sub_add_norm_sub _ (phase a • z • y) _)) ?_
  rw [← smul_sub,norm_smul,phase_norm,one_mul,norm_sub_rev (z • y)]
  unfold z at he ⊢
  linarith only [hv,he]

theorem Sim.eraser (f : Sim D P e) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ho : ‖⟪x,y⟫_ℂ‖ ≤ δ) (he : δ < 1/2) {d₁ d₂ : ℝ}
    (h₁ : ‖P x-phase (-Real.sin d₁) • x‖ < δ)
    (h₂ : ‖P y-phase (-Real.sin d₂) • y‖ < δ) :
    ‖pair x y 1‖ = 1 ∧ ‖pair x y (-1)‖ = 1 ∧
    |coherence D x y - (1+Real.cos (Real.sin d₁-Real.sin d₂))/2| ≤ 52*δ + 2*e := by
  obtain ⟨v,hv,horth,hvy,k⟩ := surrogate hx hy ho he
  have r := rotate_error f.target hvy h₂
  have ha := Regraph.contrast_error hx hv horth f.target
    (h₁.trans_le (show δ ≤ 5*δ by linarith only [(norm_nonneg _).trans ho])) r
  rw [neg_sub_neg,← Real.cos_neg,neg_sub] at ha
  have hb := f.compare_phases hx hv horth k
  refine ⟨(k 1 norm_one).1,(k (-1) (by simp)).1,?_⟩
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith only [ha,hb]

/-- With no interaction the same two input states have unit contrast. -/
theorem untouched (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ‖pair x y 1‖ = 1) :
    coherence 1 x y = 1 := by
  have he := pair_orthogonal hx hy
  rw [coherence,retain_eq,retain_eq,ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply,
    LinearIsometry.inner_map_map,LinearIsometry.inner_map_map,he,inner_self_eq_norm_sq_to_K,h]
  norm_num

#print axioms Sim.eraser
#print axioms untouched
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
