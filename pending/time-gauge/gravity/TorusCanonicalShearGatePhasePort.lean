import TorusCanonicalShearGateBasis

/-! # Interference readout on two orthogonal, gravity-bearing packets -/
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

namespace Regraph
open ADM.Slice.Branch.Coherent (select select_apply select_fix select_projection)
variable {U : Datum} {x y : ↥neutral}

open ADM.Slice.Branch.Coherent (select_born projection_norm)
variable {W : End} {d₁ d₂ : ℝ} {μ ν : Word}


/-- Probability of returning to the coherent plus input. -/
def bright (x y : ↥neutral) (W : End) (z : ℂ) : ℝ :=
  ev (W (cat x y z)) (select (cat x y 1))

def contrast (x y : ↥neutral) (W : End) : ℝ :=
  bright x y W 1 - bright x y W (-1)

theorem bright_eq (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫_ℂ = 0) (W : End) (z : ℂ) :
    bright x y W z = ‖⟪cat x y 1,W (cat x y z)⟫_ℂ‖^2 :=
  select_born (cat_norm hx hy ho (norm_one : ‖(1:ℂ)‖ = 1)) _

theorem bright_ideal (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫_ℂ = 0)
    (d e : ℝ) (z : ℂ) :
    ⟪cat x y 1,cat (phase d • x) (phase e • y) z⟫_ℂ = (phase d + z*phase e)/2 := by
  have hr : ⟪y,x⟫_ℂ = 0 := by rw [← inner_conj_symm,ho,map_zero]
  simp only [cat,mul_one,inner_add_right,inner_add_left,inner_smul_right,inner_smul_left,
    half_conj,ho,hr,inner_self_eq_norm_sq_to_K,hx,hy,RCLike.ofReal_one]
  linear_combination (phase d + z*phase e)*half_sq

theorem bright_error (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫_ℂ = 0)
    (hu : W ∈ unitary End) (hd : ‖W x - phase d₁ • x‖ < δ)
    (he : ‖W y - phase d₂ • y‖ < δ) {z : ℂ} (hz : ‖z‖ = 1) :
    |bright x y W z - ‖(phase d₁ + z*phase d₂)/2‖^2| ≤ 4*δ := by
  have h : ‖cat x y 1‖ = 1 := cat_norm hx hy ho norm_one
  have hu₁ : ‖W (cat x y z)‖ = 1 := (apply_norm hu _).trans (cat_norm hx hy ho hz)
  have hu₂ : ‖cat (phase d₁ • x) (phase d₂ • y) z‖ = 1 := by
    apply cat_norm _ _ _ hz
    · rw [norm_smul,phase_norm,hx,one_mul]
    · rw [norm_smul,phase_norm,hy,one_mul]
    · rw [inner_smul_left,inner_smul_right,ho,mul_zero,mul_zero]
  have he' : ‖W (cat x y z) - cat (phase d₁ • x) (phase d₂ • y) z‖ ≤ 2*δ := by
    rw [cat,cat,map_add,map_smul,map_smul,add_sub_add_comm,← smul_sub,← smul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,norm_mul,hz,mul_one,← mul_add]
    have hs : ‖half‖ ≤ 1 := by nlinarith [half_norm]
    nlinarith [norm_nonneg (W x-phase d₁ • x),norm_nonneg (W y-phase d₂ • y)]
  rw [bright_eq hx hy ho,← bright_ideal hx hy ho,sq_sub_sq,abs_mul]
  have ci (v : ↥neutral) (hv : ‖v‖ = 1) : ‖⟪cat x y 1,v⟫_ℂ‖ ≤ 1 := by
    simpa [h,hv] using norm_inner_le_norm (𝕜:=ℂ) (cat x y 1) v
  refine (mul_le_mul (b := 2) (d := 2*δ) ?_ (abs_norm_sub_norm_le _ _ |>.trans ?_)
    (abs_nonneg _) (by norm_num)).trans (by linarith)
  · rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    linarith [ci _ hu₁,ci _ hu₂]
  · rw [← inner_sub_right]
    exact (norm_inner_le_norm _ _).trans (by rwa [h,one_mul])

#print axioms bright_eq
#print axioms bright_error
end Regraph
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
