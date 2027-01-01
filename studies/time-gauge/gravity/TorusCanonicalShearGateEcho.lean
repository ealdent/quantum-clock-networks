import TorusCanonicalShearGateLaunch
import TorusCanonicalShearGateReader
import SliceBranchTensor

/-! # The nonlinear chart between preparation and the measurement pulse -/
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
  {w : Window u a} {p₁ p₂ T₁ T₂ ε₁ ε₂ : ℝ}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}

variable {ι : Type} [Fintype ι] {A : ι → End}

/-- Corrected instrument followed by the inverse of the preparation and
clock propagation. Only the interference check requires this reversal. -/
def echo (F : Gate ↥neutral) (A : ι → End) (b : ι) : End :=
  F.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((A b).comp F.toLinearIsometry.toContinuousLinearMap)

omit [Fintype ι] in
theorem echo_apply (F : Gate ↥neutral) (A : ι → End) (b : ι) (x : ↥neutral) :
    echo F A b x = F.symm (A b (F x)) := rfl

theorem echo_complete (F : Gate ↥neutral) (hA : Complete A) : Complete (echo F A) := by
  have he (x y : ↥neutral) : ∑ b, ⟪A b x,A b y⟫_ℂ = ⟪x,y⟫_ℂ := by
    have hh := congrArg (fun B : End => ⟪x,B y⟫_ℂ)
      (show ∑ b, star (A b) * A b = 1 from hA)
    simp only [ContinuousLinearMap.sum_apply,inner_sum,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.one_apply] at hh
    exact hh
  unfold Complete
  apply ContinuousLinearMap.ext; intro y; apply ext_inner_left ℂ; intro x
  simp only [ContinuousLinearMap.sum_apply,inner_sum,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    echo_apply,LinearIsometryEquiv.inner_map_map,he,ContinuousLinearMap.one_apply]

theorem op_contract (hA : Complete A) (b : ι) (x : ↥neutral) : ‖A b x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← hA.iso x]
  exact Finset.single_le_sum (f:=fun e => ‖A e x‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ b)

def input (i : Site) (x y : ℂ) : ↥neutral := x • vacuum + y • S i vacuum

theorem size (i : Site) (x y : ℂ) :
    ‖input i x y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [input,norm_add_sq (𝕜:=ℂ),inner_smul_left,inner_smul_right,ground_orthogonal,mul_zero,
    mul_zero,map_zero,norm_smul,norm_smul,apply_norm (S_unit i),
    vacuum_unit,mul_one,mul_one]
  ring

theorem input_unit (i : Site) {x y : ℂ} (h : ‖x‖^2 + ‖y‖^2 = 1) :
    ‖input i x y‖ = 1 := by
  have he := (size i x y).trans h
  nlinarith only [norm_nonneg (input i x y),he]

/-- The gate on actual gravitational occupations, followed by the actual
continuum chart evolution. No assumption of a tensor factor at time t. -/
def run (w : Window u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (j : Fin 5) (i : Site) (p₁ p₂ h t : ℝ) : Gate ↥neutral :=
  (Causal.gate (drive_unit i a ρ j h p₁ p₂)).trans (clockU (atPlanck β h) ρ w t)

theorem run_apply (w : Window u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (j : Fin 5) (i : Site) (p₁ p₂ h t : ℝ) (x : ↥neutral) :
    run w β ρ j i p₁ p₂ h t x =
      clockU (atPlanck β h) ρ w t (drive i a ρ j h p₁ p₂ x) := rfl

/-- Only the precision used in preparing and measuring the chart enters this
instrument. In particular it has no inputs for the strengths, time or trajectory. -/
def pulseAt (i : Site) (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h ν : ℝ) :=
  corrected i (coupler a ρ j h ν)

theorem pulseAt_complete (i : Site) (a : ℝ) (ρ : TorusQuantum.Width)
    (j : Fin 5) (h ν : ℝ) : Complete (pulseAt i a ρ j h ν) := ready _ _ _ _ _ _

theorem echo_weight (F : Gate ↥neutral) (i : Site) (G : End) (b : Fin 2)
    (x : ↥neutral) : ev (F x) (effect i G b) =
      ‖echo F (corrected i G) b x‖^2 := by
  rw [echo_apply,LinearIsometryEquiv.norm_map,probability]

theorem joint (F : Gate ↥neutral) (i : Site) (hA : Complete A) :
    Complete (fun b : ι × Fin 2 => fork (S i) b.2 * echo F A b.1) :=
  (echo_complete F hA).thenDo (fork_complete (S_unit i))

#print axioms joint
#print axioms echo_weight
#print axioms size
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
