import TorusCanonicalShearGateRead

/-! # Exact phase and path statistics of the gravitational input pair -/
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


def fringe (i : Site) (v : ↥neutral) := ‖fork (S i) 0 v‖^2

theorem swap_input (i : Site) (x y : ℂ) : S i (input i x y) = input i y x := by
  rw [input,input,map_add,map_smul,map_smul,← ContinuousLinearMap.mul_apply,S_sq,
    ContinuousLinearMap.one_apply,add_comm]

theorem fringe_input (i : Site) (x y : ℂ) :
    fringe i (input i x y) = (‖x‖^2 + ‖y‖^2)/2 + (conj x*y).re := by
  have he : input i x y + input i y x = input i (x+y) (x+y) := by
    simp only [input,add_smul]
    abel
  rw [fringe,Successive.fork_plus,swap_input,he,norm_smul,norm_div,
    norm_one,Complex.norm_ofNat,mul_pow,size,norm_add_sq (𝕜:=ℂ),RCLike.re_to_complex,
    RCLike.inner_apply,mul_comm y (conj x)]
  ring

theorem fringe_stable (i : Site) {v w : ↥neutral} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |fringe i v - fringe i w| ≤ 2 * ‖v-w‖ := by
  have hc := op_contract (fork_complete (S_unit i)) 0
  refine (squared_error ((hc v).trans hv) ((hc w).trans hw)).trans ?_
  rw [← map_sub]
  exact mul_le_mul_of_nonneg_left (hc _) (by norm_num)

def retained (ν d e : ℝ) (x y : ℂ) :=
  (‖x‖^2+‖y‖^2)/2 + (conj x*y).re * Real.cos (ν*(d-e))

theorem fringes (i : Site) (ν d e : ℝ) (x y : ℂ) :
    fringe i (predict i ν d e x y 0) + fringe i (predict i ν d e x y 1) =
    retained ν d e x y := by
  let α := angle ν d
  let β := angle ν e
  have he : ν*(d-e) = α-β := by unfold α β angle;ring
  have cs (r s : ℝ) :
      (conj ((r:ℂ)*x) * ((s:ℂ)*y)).re = r*s*(conj x*y).re := by
    rw [map_mul,Complex.conj_ofReal,
      show (r:ℂ)*conj x*((s:ℂ)*y) = (↑(r*s):ℂ)*(conj x*y) by
        rw [Complex.ofReal_mul];ring,Complex.re_ofReal_mul]
  have sn (r s : ℝ) :
      (conj ((r:ℂ)*Complex.I*x) * ((s:ℂ)*Complex.I*y)).re = r*s*(conj x*y).re := by
    rw [← cs,show conj ((r:ℂ)*Complex.I*x) * ((s:ℂ)*Complex.I*y) =
      conj ((r:ℂ)*x)*((s:ℂ)*y) by
        simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
        linear_combination -(r:ℂ)*conj x*(s:ℂ)*y * Complex.I_sq]
  rw [predict,predict,fringe_input,fringe_input,gain_zero,gain_zero,gain_one,gain_one,
    cs,sn,retained,he,Real.cos_sub]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,mul_pow,sq_abs]
  unfold α β
  linear_combination (‖x‖^2/2) * Real.sin_sq_add_cos_sq (angle ν d) +
    (‖y‖^2/2) * Real.sin_sq_add_cos_sq (angle ν e)

#print axioms fringe_input
#print axioms fringes
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
