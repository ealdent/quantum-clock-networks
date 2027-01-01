import TorusCanonicalShearGateSequence

/-! # Exact binary experiment, with explicit pricing of simulation error -/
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


open ADM.Slice.Pointer (circuit circuit_formula)

def arm₂ {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    (P : Op Z) (x : Z) (b : Bool) := (1/2:ℂ) • (P x - ADM.Slice.GraphFlux.arm b • x)

def yes (D : Device) (x : ↥neutral) := ‖arm₂ D (start x) true‖^2

theorem split (hD : D ∈ unitary Device) (x : Port) :
    circuit (asGate hD) (ADM.Slice.Pointer.phase _ Complex.norm_I) (join x 0) =
    join (arm₂ D x false) (arm₂ D x true) := by
  rw [circuit_formula]
  change join ((1/2:ℂ) • (D x + Complex.I • x)) ((1/2:ℂ) • (D x - Complex.I • x)) = _
  simp only [arm₂,ADM.Slice.GraphFlux.arm,if_true,Bool.false_eq_true,if_false,neg_smul,sub_neg_eq_add]

theorem complete (hD : D ∈ unitary Device) (x : Port) :
    ‖arm₂ D x false‖^2 + ‖arm₂ D x true‖^2 = ‖x‖^2 := by
  rw [← join_sq,← split hD,LinearIsometryEquiv.norm_map,join_sq,norm_zero]
  norm_num

theorem Sim.amplitude (f : Sim D P e) (x : ↥neutral) (b : Bool) :
    ‖arm₂ D (start x) b - start (arm₂ P x b)‖ ≤ 1/2 * (e*‖x‖) := by
  rw [arm₂,arm₂,map_smul,map_sub,map_smul,← smul_sub,sub_sub_sub_cancel_right,
    norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (f.error x) (by norm_num)

theorem Sim.yes_cost (f : Sim D P e) (x : ↥neutral) :
    |yes D x - ‖arm₂ P x true‖^2| ≤ e*‖x‖^2 := by
  have hv : ‖arm₂ D (start x) true‖ ≤ ‖x‖ := by
    have hk := complete f.unit (start x)
    rw [LinearIsometry.norm_map] at hk
    nlinarith [norm_nonneg x,sq_nonneg ‖arm₂ D (start x) false‖]
  have hu : ‖arm₂ P x true‖ ≤ ‖x‖ := by
    rw [arm₂,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
    rw [apply_norm f.target,norm_smul,show ‖ADM.Slice.GraphFlux.arm true‖ = 1 by
      simp [ADM.Slice.GraphFlux.arm]]
    linarith
  have he := (abs_norm_sub_norm_le _ _).trans (f.amplitude x true)
  rw [LinearIsometry.norm_map] at he
  rw [yes,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine (mul_le_mul (b:=2*‖x‖) ?_ he (abs_nonneg _) (by positivity)).trans_eq (by ring)
  linarith

theorem matches_yes {X Y : End} (hX : X ∈ unitary End) (hY : Y ∈ unitary End)
    (v : ↥neutral) : ‖arm₂ (star (Y*X)*(X*Y)) v true‖^2 =
      ev v (Causal.effect X Y Complex.I 1) := by
  have hj := (unitary End).mul_mem hY hX
  have hu : star (Y*X) ∈ unitary End := by
    rw [unitary.mem_iff]
    erw [star_star (Y*X)]
    exact And.symm (unitary.mem_iff.mp hj)
  rw [Causal.born,← apply_norm hu (Causal.arm X Y Complex.I 1 v),Causal.arm_one,
    ContinuousLinearMap.smul_apply,map_smul,
    ContinuousLinearMap.sub_apply,map_sub,ContinuousLinearMap.smul_apply,map_smul,
    ← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,(unitary.mem_iff.mp hj).1,
    ContinuousLinearMap.one_apply,arm₂]
  rfl

#print axioms complete
#print axioms matches_yes
#print axioms Sim.yes_cost
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
