import TorusMotionIdentityEquations

/-! # Uniform control of the trace denominator on both branches -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open Real (exp)
variable {s c t : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {X A B P : Tensor R}
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 500000

open TorusAtlas.Complementary (mid actual_small midpoint_cap errorRate)
open LatticeLift (pair_rate)
open Finset

theorem denom_rate (u : Atlas s c) (d : TorusAtlas.State) :
    denom u d - 3 = avg (pair delta
      (errorRate (u.core (low d)) (u.X (low d)) (alpha c d.1) (u.P (low d)))) := by
  rw [denom,errorRate,pair_sub,pair_rate,(u.freeX _).trace,kappa_bend,two_mul (kappa _ _ _),map_sub,
    map_smul,map_zero,map_add,smul_eq_mul]
  ring

private theorem entry_bound {f : R} {a : ℝ} (h : ∀ x, |eval x f| ≤ a) :
    |avg f| ≤ a := by
  have upper : avg f ≤ avg (a • (1:R)) := LatticeGauge.compare fun x => by
    rw [map_smul,map_one,smul_eq_mul,mul_one]
    exact (abs_le.mp (h x)).2
  have lower : avg ((-a) • (1:R)) ≤ avg f := LatticeGauge.compare fun x => by
    rw [map_smul,map_one,smul_eq_mul,mul_one]
    exact (abs_le.mp (h x)).1
  rw [map_smul,avg_one,smul_eq_mul,mul_one] at upper lower
  exact abs_le.mpr ⟨lower,upper⟩

theorem denom_bound (hd : Ball s u.t d) : |denom u d - 3| ≤ 3/400 := by
  have hm (P : Tensor R) : mid P P = P := by
    rw [mid,smul_add,← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  let A := errorRate (u.core (low d)) (u.X (low d)) (alpha c d.1) (u.P (low d))
  have hA (x : Point) : TorusLapse.Cap x A (1/400) := by
    have e := midpoint_cap (low_ball hd) (actual_small (low_ball hd)) x
    rw [hm] at e
    exact e
  rw [denom_rate,pair_delta,diag,map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun i _ => entry_bound (f:=A i i) (fun x => hA x i i))).trans ?_)
  norm_num [I]

theorem denom_pos (hd : Ball s u.t d) : 0 < denom u d := by
  linarith only [(abs_le.mp (denom_bound hd)).1]

theorem theta_pos (hd : Ball s u.t d) : 0 < theta u d :=
  div_pos (by norm_num) (denom_pos hd)

theorem theta_bound (hd : Ball s u.t d) : |theta u d - 1| ≤ 1/399 := by
  have he := denom_bound hd
  have hp := denom_pos hd
  rw [theta,div_sub_one hp.ne',abs_div,abs_of_pos hp,abs_sub_comm,div_le_iff₀ hp]
  linarith only [he,(abs_le.mp he).1]

theorem theta_range (hd : Ball s u.t d) : 1/2 ≤ theta u d ∧ theta u d ≤ 2 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (theta_bound hd)
  constructor <;> linarith only [h₁,h₂]

#print axioms denom_rate
#print axioms denom_bound
#print axioms denom_pos
#print axioms theta_pos
#print axioms theta_bound
#print axioms theta_range
end ADM.Quantum.Motion
