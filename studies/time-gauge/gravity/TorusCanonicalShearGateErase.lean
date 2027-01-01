import TorusCanonicalShearGateContrastPort

/-! # Restoring the order outputs and forgetting the binary port -/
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


/-- The downstream projection is applied to each *unnormalized* port vector
after undoing the reference order. This sums joint probabilities. -/
def erased (A B : Wire) (n : ℕ) (L : Marks) (h t : ℝ)
    (x y : ↥neutral) (z : ℂ) : ℝ :=
  ∑ b : Bool, ev (star (B n L h t * A n L h t)
    (output A B n L h t b (cat x y z))) (select (cat x y 1))

def visibility (A B : Wire) (n : ℕ) (L : Marks) (h t : ℝ) (x y : ↥neutral) : ℝ :=
  erased A B n L h t x y 1 - erased A B n L h t x y (-1)

theorem undo {A B : Wire} {n : ℕ} {L : Marks} (ha : A n L h t ∈ unitary End)
    (hb : B n L h t ∈ unitary End) (u : ↥neutral) (bit : Bool) :
    star (B n L h t * A n L h t) (output A B n L h t bit u) =
      (1/2:ℂ) • (unwind A B n L h t u - ADM.Slice.GraphFlux.arm bit • u) := by
  have he := (unitary.mem_iff.mp ((unitary End).mul_mem hb ha)).1
  rw [output_eq,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,map_smul,map_sub,map_smul,
    ← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,he,
    ContinuousLinearMap.one_apply]
  rfl

theorem erased_eq {n : ℕ} {L : Marks} (ha : A n L h t ∈ unitary End)
    (hb : B n L h t ∈ unitary End) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫_ℂ = 0)
    (z : ℂ) : erased A B n L h t x y z =
    (bright x y (unwind A B n L h t) z + bright x y 1 z)/2 := by
  have k := cat_norm hx hy ho (norm_one : ‖(1:ℂ)‖ = 1)
  have hq (v : ↥neutral) : ev v (select (cat x y 1)) = ‖⟪cat x y 1,v⟫_ℂ‖^2 := select_born k _
  rw [erased,Fintype.sum_bool,undo ha hb,undo ha hb,hq,hq,
    bright_eq hx hy ho,bright_eq hx hy ho,ContinuousLinearMap.one_apply]
  simp only [ADM.Slice.GraphFlux.arm,if_true,Bool.false_eq_true,if_false,neg_smul,
    sub_neg_eq_add,inner_smul_right,inner_sub_right,inner_add_right]
  rw [norm_mul,norm_mul (1/2:ℂ),norm_div,norm_one,Complex.norm_ofNat,
    mul_pow,mul_pow,norm_sub_sq (𝕜:=ℂ),norm_add_sq (𝕜:=ℂ),norm_mul,Complex.norm_I,one_mul]
  ring

theorem visibility_eq {n : ℕ} {L : Marks} (ha : A n L h t ∈ unitary End)
    (hb : B n L h t ∈ unitary End) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫_ℂ = 0) :
    visibility A B n L h t x y = (1 + contrast x y (unwind A B n L h t))/2 := by
  rw [visibility,erased_eq ha hb hx hy ho,erased_eq ha hb hx hy ho,
    ← contrast_one hx hy ho,contrast,contrast]
  ring

#print axioms erased_eq
#print axioms visibility_eq
end Regraph
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
