import TorusCanonicalShearGateDigitalGraph

/-! # A downstream phase measurement including the imperfectly reset qubit -/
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


/-- Joint success with a projection back onto the bright channel and qubit zero.
The order outcome is forgotten, without conditioning on any reset. -/
def retain (D : Device) (v x : ↥neutral) : ℝ :=
  ∑ b : Bool, ‖⟪start v,arm₂ D (start x) b⟫_ℂ‖^2

theorem retain_eq (D : Device) (v x : ↥neutral) :
    retain D v x = (‖⟪start v,D (start x)⟫_ℂ‖^2 + ‖⟪v,x⟫_ℂ‖^2)/2 := by
  rw [retain,Fintype.sum_bool]
  simp only [arm₂,ADM.Slice.GraphFlux.arm,if_true,Bool.false_eq_true,if_false,neg_smul,
    sub_neg_eq_add,inner_smul_right,inner_sub_right,inner_add_right,LinearIsometry.inner_map_map]
  rw [norm_mul,norm_mul (1/2:ℂ),norm_div,norm_one,Complex.norm_ofNat,mul_pow,mul_pow,
    norm_sub_sq (𝕜:=ℂ),norm_add_sq (𝕜:=ℂ),norm_mul,Complex.norm_I,one_mul]
  ring

theorem retain_projector (hv : ‖y‖ = 1) (D : Device) (x : ↥neutral) :
    IsStarProjection (select (start y)) ∧ retain D y x =
      ∑ b : Bool, (⟪arm₂ D (start x) b,select (start y) (arm₂ D (start x) b)⟫_ℂ).re := by
  have hy := (start.norm_map y).trans hv
  exact ⟨select_projection hy,Finset.sum_congr rfl (fun _ _ => (select_born hy _).symm)⟩

theorem Sim.retain_cost (f : Sim D P e) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |retain D y x - (‖⟪y,P x⟫_ℂ‖^2 + ‖⟪y,x⟫_ℂ‖^2)/2| ≤ e := by
  have h₁ : ‖⟪start y,D (start x)⟫_ℂ‖ ≤ 1 := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [f.norm,LinearIsometry.norm_map,LinearIsometry.norm_map,hx,hy,one_mul]
  have h₂ : ‖⟪y,P x⟫_ℂ‖ ≤ 1 := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [apply_norm f.target,hx,hy,one_mul]
  have h₃ : |‖⟪start y,D (start x)⟫_ℂ‖-‖⟪y,P x⟫_ℂ‖| ≤ e := by
    rw [← start.inner_map_map y (P x)]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← inner_sub_right]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [LinearIsometry.norm_map,hy,one_mul]
    simpa only [hx,mul_one] using f.error x
  rw [retain_eq,← sub_div,add_sub_add_right_eq_sub,sq_sub_sq,abs_div,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by
    rw [mul_comm e];exact mul_le_mul (by linarith) h₃ (abs_nonneg _) (by norm_num))

#print axioms retain_projector
#print axioms Sim.retain_cost
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
