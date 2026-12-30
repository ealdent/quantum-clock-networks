import TorusMovingRhoLower

/-! # Freezing the principal coefficient at the reference

The exact product rule places the Hessian of the full metric beside
the coefficient difference. Its uniform smallness costs only the H¹
displacement. The Hessian of the displacement itself appears solely
with the frozen coefficient. -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter TorusSpace Finset
open scoped Topology
open TorusAtlas (Atlas Ball frame)
open TorusAtlas.Local (JointAt)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

namespace Rho

variable {s c : ℝ} {u : Atlas s c} {d z : Input}

/-- Principal coefficient of volume times scalar curvature. -/
def symbol (y : Q) (i j k l : I) : R :=
  (g y).v * ((g y).b i k * (g y).b j l - (g y).b i j * (g y).b k l)

theorem symbol_sec (u : Atlas s c) (i j k l : I) :
    Sec s (fun d => symbol (u.core d) i j k l) :=
  (volume u).mul (((inverse u i k).mul (inverse u j l)).sub
    ((inverse u i j).mul (inverse u k l)))

theorem symbol_expansion (y : Q) (Y : Tensor R) :
    (g y).v * LinearRic (g y).b Y =
    ∑ i, ∑ j, ∑ k, ∑ l, symbol y i j k l * chart.d i (chart.d j (Y k l)) := by
  simp only [LinearRic,mul_sum,symbol,mul_assoc]

def frozen (u : Atlas s c) (d z : Input) : R :=
  (g (u.core z)).v * LinearRic (g (u.core z)).b (X d z)

def err (u : Atlas s c) (d z : Input) : R :=
  (rho (u.core d) - rho (u.core z)) - frozen u d z

def drift (u : Atlas s c) (d z : Input) : R :=
  ∑ i, ∑ j, ∑ k, ∑ l, chart.d i (chart.d j ((g (u.core d)).q k l)) *
    (symbol (u.core d) i j k l - symbol (u.core z) i j k l)

theorem err_eq (hd : Ball s u.t d) (hz : Ball s u.t z) :
    err u d z = drift u d z + (lower (u.core d) - lower (u.core z)) := by
  rw [err,rho_split,rho_split,frozen,← metric_sub hd hz,add_sub_add_comm,
    add_sub_right_comm,symbol_expansion,symbol_expansion,symbol_expansion]
  unfold drift
  congr 1
  simp only [← sum_sub_distrib,Pi.sub_apply,map_sub]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

private theorem dd_zero (u : Atlas s c) (i j k l : I) :
    chart.d i (chart.d j ((g (u.core (center s))).q k l)) = 0 := by
  rw [first_zero,map_zero]

theorem err_small (u : Atlas s c) : Small s (err u) := by
  have h : Small s (drift u) := by
    unfold drift
    exact Small.sum fun i => Small.sum fun j => Small.sum fun k => Small.sum fun l =>
      (symbol_sec u i j k l).est.small_left (((joint_q u k l).d j).d i) (dd_zero u i j k l)
  exact (h.add (lower_quad u).small).congrOn (U := {d | Ball s u.t d}) u.near
    fun _ hd _ hz => err_eq hd hz

theorem err_est (u : Atlas s c) : Est s H1 (err u) := by
  have h : Est s H1 (drift u) := by
    unfold drift
    exact Est.sum fun i => Est.sum fun j => Est.sum fun k => Est.sum fun l =>
      (symbol_sec u i j k l).est.mul (Coef.left (((joint_q u k l).d j).d i))
  exact (h.add (lower_quad u).est).congrOn (U := {d | Ball s u.t d}) u.near
    fun _ hd _ hz => err_eq hd hz

private theorem dd_bound (i j k l : I) (Y : Tensor R) :
    L (chart.d i (chart.d j (Y k l))) ≤ H2 Y :=
  ((L_tensor (dT chart i (dT chart j Y)) k l).trans (M_dd Y i j)).trans
    (le_add_of_nonneg_left (h1 _))

theorem frozen_est (u : Atlas s c) : Est s H2 (frozen u) := by
  unfold frozen
  simp only [symbol_expansion]
  exact Est.sum fun i => Est.sum fun j => Est.sum fun k => Est.sum fun l =>
    (Est.fixed (f := fun Y => chart.d i (chart.d j (Y k l))) (dd_bound i j k l)).mul
      (Coef.right (symbol_sec u i j k l).joint)

theorem rho_est (u : Atlas s c) :
    Est s H2 (fun d z => rho (u.core d) - rho (u.core z)) := by
  have h := (err_est u).mono (P := H2) fun _ => le_add_of_nonneg_right (J_nonneg _)
  exact (h.add (frozen_est u)).congr fun d z => (sub_add_cancel _ _).symm

#print axioms symbol_sec
#print axioms symbol_expansion
#print axioms err_eq
#print axioms err_small
#print axioms err_est
#print axioms frozen_est
#print axioms rho_est
end Rho
end ADM.Quantum.Motion.Moving
