import SliceEinsteinMetric

/-! # The actual chart foliation, including its full spatial shift -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1300000

namespace Einstein
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Homogeneous (RegularAt axisTime)
open TorusSpace (eval)
variable {s c ε t : ℝ} {u : Atlas s c} {b : Gauge u} {γ : ℝ → Quantum.TorusAtlas.State}

open Quantum.TorusAtlas.Homogeneous (normal_pair spacelike line_eq spatial_eq)
open Quantum (atPoint)

/-- Unsigned clock lapse, oriented by increasing coordinate time. -/
def lapse (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) (t : ℝ) (x : X) : ℝ :=
  |eval x (b.N (γ t))|

def shift (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) (t : ℝ) (x : X) : X :=
  fun i => eval x (b.shift (γ t) i)

def axis (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) (t : ℝ) (x : X) : V :=
  (lapse b γ t x)⁻¹ • axisTime b (γ t) x

theorem lapse_pos (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) (t : ℝ) (x : X) :
    0 < lapse b γ t x := abs_pos.mpr (right_ne_zero_of_mul (b.oriented (γ t) x).ne)

theorem pullback (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) (t : ℝ) (x v w : X) :
    Lorentz.induced (ambient b γ) (jet (horizontal t) x) v w =
      v ⬝ᵥ (atPoint (u.q (γ t)) x *ᵥ w) := by
  change Quantum.TorusAtlas.Homogeneous.line b (γ t) x
    (fderiv ℝ (horizontal t) x v) (fderiv ℝ (horizontal t) x w) = _
  simp only [horizontal_space,line_eq,spatial_eq,mul_zero,zero_smul,add_zero,zero_add]

theorem horizontal_pos (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) (t : ℝ) (x : X) :
    Lorentz.Spacelike (ambient b γ) (jet (horizontal t) x) := by
  intro v hv
  change 0 < ambient b γ (t,x) (fderiv ℝ (horizontal t) x v)
    (fderiv ℝ (horizontal t) x v)
  rw [horizontal_space]
  exact spacelike b (γ t) x hv

theorem axis_pair (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State)
    (t : ℝ) (x : X) (v : V) :
    ambient b γ (t,x) v (axis b γ t x) = -lapse b γ t x * v.1 := by
  have hp := lapse_pos b γ t x
  have he : (eval x (b.N (γ t)))^2 = lapse b γ t x ^ 2 := (sq_abs _).symm
  rw [axis,map_smul,smul_eq_mul,ambient_apply,normal_pair]
  change (lapse b γ t x)⁻¹ * (-(eval x (b.N (γ t)))^2 * v.1) = _
  rw [he]
  field_simp

theorem axis_unit (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) (t : ℝ) (x : X) :
    ambient b γ (t,x) (axis b γ t x) (axis b γ t x) = -1 := by
  rw [axis_pair,axis,axisTime,Prod.smul_fst,smul_eq_mul,mul_one,neg_mul,
    mul_inv_cancel₀ (lapse_pos b γ t x).ne']

theorem axis_orth (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) (t : ℝ) (x v : X) :
    ambient b γ (t,x) (axis b γ t x) (fderiv ℝ (horizontal t) x v) = 0 := by
  rw [horizontal_space,ambient_sym,axis_pair,mul_zero]

theorem axis_orientation (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) (t : ℝ) (x : X) :
    ambient b γ (t,x) (1,0) (axis b γ t x) < 0 := by
  rw [axis_pair,mul_one]
  exact neg_neg_of_pos (lapse_pos b γ t x)

theorem lapse_smooth (h : RegularAt b γ t) (x : X) :
    ContDiffAt ℝ ∞ (lapse b γ t) x := by
  have hf : ContDiffAt ℝ ∞ (fun y => eval y (b.N (γ t))) x :=
    (h.lapse x).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hn := right_ne_zero_of_mul (b.oriented (γ t) x).ne
  simpa only [Real.sqrt_sq_eq_abs,lapse] using ((hf.pow 2).sqrt (pow_ne_zero 2 hn))

theorem shift_smooth (h : RegularAt b γ t) (x : X) :
    ContDiffAt ℝ ∞ (shift b γ t) x := by
  rw [contDiffAt_pi]
  exact fun i => (h.shift i x).comp x (contDiffAt_const.prodMk contDiffAt_id)

variable (hr : ∀ t ∈ Ioo (-ε) ε, RegularAt b γ t)

theorem jet_mem (ht : t ∈ Ioo (-ε) ε) (x : X) :
    jet (horizontal t) x ∈ (frame b γ ε hr).dom := by
  apply Lorentz.mem_of_normal (n := axis b γ t x) ht (horizontal_pos b γ t x)
    (axis_unit b γ t x) (axis_orth b γ t x) (axis_orientation b γ t x)

theorem normal_eq (ht : t ∈ Ioo (-ε) ε) (x : X) :
    (frame b γ ε hr).n (jet (horizontal t) x) =
      (lapse b γ t x)⁻¹ • axisTime b (γ t) x := by
  apply Lorentz.frame_normal_eq (n := axis b γ t x) ht (horizontal_pos b γ t x)
    (axis_unit b γ t x) (axis_orth b γ t x) (axis_orientation b γ t x)

theorem deform_eq (ht : t ∈ Ioo (-ε) ε) (x : X) :
    deform (frame b γ ε hr) (lapse b γ t) (shift b γ t) (horizontal t) x = (1,0) := by
  rw [deform,normal_eq hr ht,smul_inv_smul₀ (lapse_pos b γ t x).ne',horizontal_space]
  change ((1,-shift b γ t x) : V) + (0,shift b γ t x) = (1,0)
  simp

/-- The actual rate of the embedding agrees with the abstract lapse-shift deformation. -/
theorem time_derivative (ht : t ∈ Ioo (-ε) ε) (x : X) :
    HasDerivAt (fun r => horizontal r x)
      (deform (frame b γ ε hr) (lapse b γ t) (shift b γ t) (horizontal t) x) t := by
  rw [deform_eq hr ht]
  exact horizontal_time t x

#print axioms pullback
#print axioms jet_mem
#print axioms normal_eq
#print axioms time_derivative

end Einstein
end ADM.Slice
