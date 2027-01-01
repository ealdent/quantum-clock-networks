import TorusCanonicalShearGateReflected

/-! # A gravitational analyzer changes and detects coherence -/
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

/-- A classical random choice of the two branches. -/
def blend (D Z : Device) (x y : ↥neutral) (r : ℝ) :=
  r*score D Z x + (1-r)*score D Z y

theorem blend_close {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (hx : |score D Z x-1/2| < δ) (hy : |score D Z y-1/2| < δ) :
    |blend D Z x y r - 1/2| < δ := by
  rw [blend,show r*score D Z x + _-1/2 =
    r*(score D Z x-1/2)+(1-r)*(score D Z y-1/2) by ring]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hr.1,abs_of_nonneg (sub_nonneg.mpr hr.2)]
  let b := max |score D Z x-1/2| |score D Z y-1/2|
  calc
    _ ≤ r*b + (1-r)*b := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hr.1)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hr.2))
    _ = b := by ring
    _ < _ := max_lt hx hy

theorem parity_change (hD : D ∈ unitary Device) (hz : Z ∈ unitary Device)
    (hx : ‖x‖ = 1) :
    |score D Z x - score 1 Z x| ≤
      ‖(fork Z 0*D - D*fork Z 0) (start x)‖ := by
  have hi (v : Port) : ‖D v‖ = ‖v‖ := (asGate hD).norm_map v
  have hx' := (start.norm_map x).trans hx
  have ha := pass_le hz (D (start x))
  rw [hi,hx'] at ha
  have hb := pass_le hz (start x)
  rw [hx'] at hb
  rw [score_eq,score_eq,ContinuousLinearMap.one_apply,← sub_div,
    add_sub_add_right_eq_sub,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),sq_sub_sq,abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  refine (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ?_
  rw [mul_comm _ 2]
  refine mul_le_mul (by linarith only [ha,hb]) ?_ (abs_nonneg _) (by norm_num)
  rw [← hi (fork Z 0 (start x))]
  exact abs_norm_sub_norm_le _ _

theorem initial_arm (hQ : Q ∈ unitary End) (hs : Q x = y) (ht : Q y = x) :
    score 1 (plain hQ) x = score 1 (plain hQ) y := by
  have he : fork Q 0 x = fork Q 0 y := by rw [fork_plus,fork_plus,hs,ht,add_comm]
  simp only [score_eq,ContinuousLinearMap.one_apply,pass_start,he]

theorem initial_gap (hQ : Q ∈ unitary End) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ‖⟪x,y⟫_ℂ‖ ≤ δ) (hs : Q x = y) :
    |score 1 (plain hQ) x - 1/2| ≤ δ/2 := by
  rw [score_eq,ContinuousLinearMap.one_apply,add_self_div_two]
  exact pass_x hQ hx hy hxy hs

#print axioms parity_change
#print axioms initial_arm
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
