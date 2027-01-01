import TorusCanonicalShearGatePure

/-! # Uniform estimates for two coherent inputs and one disturbed measurement -/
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


private theorem matrix_cost {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    {x x' y y' : Z} (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1) (hy : ‖y‖ = 1) (hy' : ‖y'‖ = 1) :
    |‖⟪x,y⟫_ℂ‖^2-‖⟪x',y'⟫_ℂ‖^2| ≤ 2*(‖x-x'‖ + ‖y-y'‖) := by
  have h₁ := norm_inner_le_norm (𝕜:=ℂ) x y
  have h₂ := norm_inner_le_norm (𝕜:=ℂ) x' y'
  rw [hx,hy,one_mul] at h₁
  rw [hx',hy',one_mul] at h₂
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine mul_le_mul (by linarith only [h₁,h₂]) ((abs_norm_sub_norm_le _ _).trans ?_)
    (abs_nonneg _) (by norm_num)
  rw [show ⟪x,y⟫_ℂ - ⟪x',y'⟫_ℂ = ⟪x-x',y⟫_ℂ + ⟪x',y-y'⟫_ℂ by
    rw [inner_sub_left,inner_sub_right]; abel]
  refine (norm_add_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
    (norm_inner_le_norm _ _)).trans_eq ?_)
  rw [hy,hx',mul_one,one_mul]

theorem Sim.stable (f : Sim D P e)
    (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1) (hy : ‖y‖ = 1) (hy' : ‖y'‖ = 1) :
    |retain D x y - retain D x' y'| ≤ 2*(‖x-x'‖ + ‖y-y'‖) := by
  have h₀ := matrix_cost hx hx' hy hy'
  have h₁ := matrix_cost ((start.norm_map _).trans hx) ((start.norm_map _).trans hx')
    ((f.norm (start y)).trans ((start.norm_map _).trans hy))
    ((f.norm (start y')).trans ((start.norm_map _).trans hy'))
  rw [← map_sub,← map_sub D,← map_sub,LinearIsometry.norm_map,f.norm,LinearIsometry.norm_map] at h₁
  rw [retain_eq,retain_eq]
  rw [abs_le] at h₀ h₁ ⊢
  constructor <;> linarith only [h₀,h₁]

def coherence (D : Device) (x y : ↥neutral) : ℝ :=
  retain D (pair x y 1) (pair x y 1) - retain D (pair x y 1) (pair x y (-1))

theorem Sim.compare_cat (f : Sim D P e)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫_ℂ = 0) {z : ℂ} (hz : ‖z‖ = 1) :
    |retain D (cat x y 1) (cat x y z) -
      (Regraph.bright x y P z + Regraph.bright x y 1 z)/2| ≤ e := by
  have k := f.retain_cost (cat_norm hx hy ho hz) (cat_norm hx hy ho norm_one)
  rw [bright_eq hx hy ho,bright_eq hx hy ho,ContinuousLinearMap.one_apply]
  exact k

theorem Sim.compare_phases (f : Sim D P e) (hx : ‖x‖ = 1)
    {v : ↥neutral} (hv : ‖v‖ = 1) (ho : ⟪x,v⟫_ℂ = 0)
    (h : ∀ θ : ℂ, ‖θ‖ = 1 → ‖pair x y θ‖ = 1 ∧ ‖pair x y θ - cat x v θ‖ ≤ 4*δ) :
    |coherence D x y - (1+contrast x v P)/2| ≤ 32*δ+2*e := by
  have h₁ := h 1 norm_one
  have hm : ‖(-1:ℂ)‖ = 1 := by simp
  have h₂ := h (-1) hm
  have h₃ := cat_norm hx hv ho norm_one
  have h₄ := cat_norm hx hv ho hm
  have ha := f.stable h₁.1 h₃ h₁.1 h₃
  have hb := f.stable h₁.1 h₃ h₂.1 h₄
  have hc := f.compare_cat hx hv ho norm_one
  have hd := f.compare_cat hx hv ho hm
  have hu := Regraph.contrast_one hx hv ho
  rw [contrast] at hu
  rw [coherence,contrast]
  rw [abs_le] at ha hb hc hd ⊢
  constructor <;> linarith only [ha,hb,hc,hd,hu,h₁.2,h₂.2]

#print axioms Sim.stable
#print axioms Sim.compare_phases
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
