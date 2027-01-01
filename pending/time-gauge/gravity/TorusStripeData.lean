import TorusStripeBase

/-! # The initial point of the infinite atlas -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open Helix (ray plus plus_tt polarized polarized_frame anisotropy frame_anisotropy screw)
open LocalHessian (sine sine_eval phase)
open TensorForm (shift)
open LatticeTT (tensor)
open LatticeLift (flux)

def block (a b c : R) : Tensor R := ![![a,0,0],![0,b,0],![0,0,c]]

theorem block_sym (a b c : R) : Sym (block a b c) := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem block_pair (a b c d e f : R) :
    pair (block a b c) (block d e f) = a*d + b*e + c*f := by
  simp [pair,block,Fin.sum_univ_three]

theorem block_trace (a b c : R) :
    pair (delta : Tensor R) (block a b c) = a + b + c := by
  simp [pair,block,delta,Fin.sum_univ_three]

theorem block_scale (a b c : R) (r : ℝ) :
    r • block a b c = block (r • a) (r • b) (r • c) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [block]

def mode : Coord := polarized plus 1

theorem frame_mode : frame mode = block 0 (cs 0) (-(cs 0)) := by
  have h₁ : sine ray.val (shift 1) = cs 0 := by
    apply eval_ext; intro x
    simp [sine_eval,phase,shift,ray,Fin.sum_univ_three,Real.sin_add_pi_div_two]
  rw [mode,polarized_frame plus_tt]
  funext i j
  apply eval_ext; intro x
  fin_cases i <;> fin_cases j <;> simp [tensor,h₁,block,plus]

theorem frame_axis : frame anisotropy = block (-2) 1 1 := by
  rw [frame_anisotropy]
  funext i j
  apply eval_ext; intro x
  fin_cases i <;> fin_cases j <;> simp [screw,block,map_ofNat]

/-- The free momentum needs a homogeneous shear of order p² as well as
the fundamental cosine. No higher free wave has been supplied. -/
def seed (p : ℝ) : Coord := p • mode + (-(mass p)/6 : ℝ) • anisotropy

def data (s H p : ℝ) : State :=
  (s,0,Real.exp (2*s) • (H * Real.exp s) • seed p)

theorem data_zero (s H : ℝ) : data s H 0 = (s,0,0) := by simp [data,seed,mass]

theorem data_continuous (s H : ℝ) : Continuous (data s H) := by
  unfold data seed mass; fun_prop

theorem data_near (u : Atlas s (-4*H)) :
    ∀ᶠ p in 𝓝 (0:ℝ), Ball s u.t (data s H p) :=
  (data_continuous s H).continuousAt.eventually (by rw [data_zero]; exact u.near)

theorem branch (u : Atlas s (-4*H)) : H ≠ 0 := right_ne_zero_of_mul u.branch

variable (hd : Ball s u.t (data s H p))
include hd

theorem raw : Real.exp (-(2*s)) • u.K (data s H p) =
    (H * Real.exp s) • frame (seed p) := by
  rw [u.K_eq hd]
  change Real.exp (-(2*s)) • frame (Real.exp (2*s) • (H * Real.exp s) • seed p) = _
  rw [map_smul,map_smul,smul_smul,Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne',one_smul]

theorem no_position : u.X (data s H p) = 0 := by
  rw [u.X_eq hd]
  exact map_zero frame

theorem core : u.core (data s H p) = flat 0 := by
  apply Subtype.ext
  rw [← data_eq (u.core _),← data_eq (flat 0),u.metric,no_position hd,add_zero,u.phi,flat_q]
  rfl

theorem actual_metric : u.q (data s H p) = Real.exp (2*s) • (delta : Tensor R) := by
  change Real.exp (2*s) • (g (u.core (data s H p))).q = _
  rw [core hd,flat_q]

theorem neutral : u.charge (data s H p) = 0 := by
  funext j
  rw [Atlas.charge,no_position hd]
  simp [flux]

theorem vacuum : LatticeExact.Vacuum (-4*H) (u.z (data s H p)) (u.W (data s H p)) :=
  (u.vacuum_iff hd).mpr (neutral hd)

#print axioms data_near
#print axioms actual_metric
#print axioms vacuum

end ADM.Quantum.TorusAtlas.Stripe
