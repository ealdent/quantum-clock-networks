import TorusCanonicalShearGatePass

/-! # Relative phase on coincident wave preparations -/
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

variable {z : ℂ} {d₁ d₂ : ℝ}

def fringeValue (d e : ℝ) (z : ℂ) := ‖(phase d + z*phase e)/2‖^2

def parityLaw (d e : ℝ) (z : ℂ) := (fringeValue d e z + fringeValue 0 0 z)/2

theorem cat_le_two (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    ‖cat x y z‖ ≤ 2 := by
  rw [cat]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_mul,hx,hy,hz]
  nlinarith [half_norm]

theorem phase_cat (hx : Q x = y) (hy : Q y = x) (d e : ℝ) (z : ℂ) :
    fork Q 0 (cat (phase d • x) (phase e • y) z) =
      ((phase d + z*phase e)/2) • cat x y 1 := by
  rw [fork_plus,cat,cat,map_add,map_smul,map_smul,map_smul,map_smul,hx,hy]
  module

theorem phase_cat_weight (hQ : Q ∈ unitary End) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ‖⟪x,y⟫_ℂ‖ ≤ δ) (hs : Q x = y) (ht : Q y = x) (d e : ℝ)
    (hz : ‖z‖ = 1) :
    |‖fork (plain hQ) 0 (start (cat (phase d • x) (phase e • y) z))‖^2 -
      fringeValue d e z| ≤ δ := by
  have hc : ‖(phase d+z*phase e)/2‖ ≤ 1 := by
    rw [norm_div,Complex.norm_ofNat]
    have hk := norm_add_le (phase d) (z*phase e)
    rw [norm_mul,phase_norm,phase_norm,hz] at hk
    linarith only [hk]
  rw [pass_start,LinearIsometry.norm_map,phase_cat hs ht,norm_smul,mul_pow,fringeValue,
    ← mul_sub_one,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hc)).trans (cat_near hx hy hxy norm_one)

theorem shifted_cat (hz : ‖z‖ = 1)
    (h : ‖D (start x) - phase d₁ • start x‖ ≤ δ)
    (k : ‖D (start y) - phase d₂ • start y‖ ≤ δ) :
    ‖D (start (cat x y z)) - start (cat (phase d₁ • x) (phase d₂ • y) z)‖ ≤ 2*δ := by
  simp only [cat,map_add,map_smul]
  rw [add_sub_add_comm,← smul_sub,← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_mul,hz,mul_one,← mul_add]
  have hs : ‖half‖ ≤ 1 := by nlinarith [half_norm]
  nlinarith [norm_nonneg (D (start x)-phase d₁ • start x),
    norm_nonneg (D (start y)-phase d₂ • start y)]

#print axioms phase_cat_weight
#print axioms shifted_cat
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
