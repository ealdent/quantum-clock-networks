import TorusCanonicalShearGateEcho

/-! # Error budget for the entire coherent two-branch preparation -/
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


def predict (i : Site) (ν d e : ℝ) (x y : ℂ) (b : Fin 2) :=
  input i (gain b (angle ν d) * x) (gain b (angle ν e) * y)

theorem bounds {x y : ℂ} (hu : ‖x‖^2 + ‖y‖^2 = 1) : ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 := by
  constructor <;> nlinarith [sq_nonneg ‖x‖,sq_nonneg ‖y‖]

theorem predict_bound (i : Site) (ν d e : ℝ) {x y : ℂ} (hu : ‖x‖^2 + ‖y‖^2 = 1)
    (b : Fin 2) : ‖predict i ν d e x y b‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [predict,size,one_pow,← hu,norm_mul,norm_mul]
  exact add_le_add
    (pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_right (gain_bound b _) (norm_nonneg x)).trans_eq (one_mul _)) 2)
    (pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_right (gain_bound b _) (norm_nonneg y)).trans_eq (one_mul _)) 2)

def err (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h d : ℝ) (x : ↥neutral) :=
  ‖Readout.meter a ρ j h x - (d:ℂ) • x‖

theorem deviation (i k : Site) (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5)
    (h ν d e : ℝ) (F : Gate ↥neutral) {x y : ℂ} (hu : ‖x‖^2 + ‖y‖^2 = 1)
    (b : Fin 2) :
    ‖echo F (pulseAt k a ρ j h ν) b (input i x y) - predict i ν d e x y b‖ ≤
      |ν| * (err a ρ j h d (F vacuum) + err a ρ j h e (F (S i vacuum))) := by
  let A := pulseAt k a ρ j h ν b
  have pair (r : ℝ) (x : ℂ) (u : ↥neutral) (hx : ‖x‖ ≤ 1) :
      ‖A (x • u) - (gain b (angle ν r) * x) • u‖ ≤ |ν| * err a ρ j h r u := by
    rw [map_smul,mul_comm (gain _ _),← smul_smul,← smul_sub,norm_smul]
    exact ((mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans_eq (one_mul _)).trans
      (reading_error a ρ j h ν k b u r)
  rw [← F.norm_map (_ - _),map_sub,echo_apply,LinearIsometryEquiv.apply_symm_apply,
    predict,input,input,map_add,map_add,map_add,map_smul F,map_smul F,map_smul F,map_smul F,
    add_sub_add_comm,mul_add]
  exact (norm_add_le _ _).trans (add_le_add
    (pair d x _ (bounds hu).1) (pair e y _ (bounds hu).2))

#print axioms deviation
#print axioms predict_bound
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
