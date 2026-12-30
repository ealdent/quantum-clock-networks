import TorusMovingBendMixed
import TorusMotionTaylor

/-! # Metric Taylor remainder between arbitrary moving endpoints

The step contains the full free position difference, including constant
modes. The comparison with a vanishing momentum is made in the finite
matrix space at each spatial point. It needs no static solution chart.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Ball frame)
open TorusAtlas.Local (JointAt)
open TorusAtlas.Complementary (mid)
open TorusLapse (Cap)
open Real (exp)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000

variable {s c ε : ℝ} {u : Atlas s c} {d z : Input}

namespace Rest

open Taylor (Block point gap kinetic data origin)

def step (X : Tensor R) (x : Point) : Block := (point x X, 0)
def vacuum (u : Atlas s c) (z : Input) (x : Point) : Block :=
  (point x (g (u.core z)).q,0)

theorem chart_gap (hd : Ball s u.t d) (hz : Ball s u.t z) (x : Point) :
    eval x (restK (u.core d) (u.core z) (displacement d z) (u.P z)) =
      gap kinetic (data u z x) (step (displacement d z) x) :=
  Taylor.rest_gap (u.sym z) (TorusAtlas.frame_free _).sym (displacement_metric hd hz) x

theorem vacuum_zero (hd : Ball s u.t d) (hz : Ball s u.t z) (x : Point) :
    gap kinetic (vacuum u z x) (step (displacement d z) x) = 0 := by
  have h := Taylor.rest_gap (show Sym (0 : Tensor R) from fun _ _ => rfl)
    (TorusAtlas.frame_free _).sym (displacement_metric hd hz) x
  rw [restK_vacuum,map_zero] at h
  exact h.symm

theorem step_small (u : Atlas s c) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ p in 𝓝 (diagonal s), ∀ x, ‖step (displacement p.1 p.2) x‖ < r := by
  have h := Taylor.data_small u (show 0 < r/2 by positivity)
  filter_upwards [h.prod_nhds h,u.near.prod_nhds u.near] with p hp hb x
  have h₁ := norm_sub_le (data u p.1 x - origin) (data u p.2 x - origin)
  rw [sub_sub_sub_cancel_right] at h₁
  have h₂ : ‖data u p.1 x - data u p.2 x‖ < r :=
    h₁.trans_lt (by linarith only [hp.1 x,hp.2 x])
  have hy := (norm_fst_le _).trans_lt h₂
  simpa only [data,Prod.fst_sub,displacement_metric hb.1 hb.2,Taylor.point_add,
    add_sub_cancel_left,step,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] using hy

theorem vacuum_close (u : Atlas s c) (z : Input) (x : Point) :
    ‖vacuum u z x - origin‖ ≤ ‖data u z x - origin‖ :=
  calc
    _ = ‖(data u z x - origin).1‖ := by
      simp only [vacuum,origin,Prod.norm_def,Prod.snd_sub,Prod.fst_sub,sub_zero,norm_zero,
        max_eq_left (norm_nonneg _),data]
    _ ≤ _ := norm_fst_le _

theorem momentum_close (u : Atlas s c) (z : Input) (x : Point) :
    ‖data u z x - vacuum u z x‖ ≤ ‖data u z x - origin‖ := by
  calc
    _ = ‖(data u z x - origin).2‖ := by
      simp only [data,vacuum,origin,Prod.norm_def,Prod.snd_sub,Prod.fst_sub,sub_self,norm_zero,
        max_eq_right (norm_nonneg _)]
    _ ≤ _ := norm_snd_le _

theorem step_sq (X : Tensor R) (x : Point) :
    ‖step X x‖^2 ≤ eval x (pair X X) := by
  rw [step,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  simp only [pair,map_sum,← sq]
  have h := fun i => Finset.sum_nonneg (s:=Finset.univ) (fun j _ => sq_nonneg (eval x (X i j)))
  apply (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun i _ => h i)).mp
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
  rw [Real.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (Finset.single_le_sum (f:=fun k => eval x (X i k)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => h k) (Finset.mem_univ i))

theorem avg_step {C : ℝ} {f : R} {X : Tensor R} (hc : 0 ≤ C)
    (h : ∀ x, |eval x f| ≤ C * ‖step X x‖^2) : |avg f| ≤ C * M X^2 := by
  have hh (x : Point) : |eval x f| ≤ eval x (C • pair X X) := by
    rw [map_smul,smul_eq_mul]
    exact (h x).trans (mul_le_mul_of_nonneg_left (step_sq X x) hc)
  rw [M_sq,← smul_eq_mul,← map_smul]
  apply abs_le.mpr
  constructor
  · rw [← map_neg]
    exact LatticeGauge.compare fun x => by rw [map_neg]; exact (abs_le.mp (hh x)).1
  · exact LatticeGauge.compare fun x => (abs_le.mp (hh x)).2

#print axioms chart_gap
#print axioms vacuum_zero
#print axioms step_small
#print axioms step_sq
#print axioms avg_step
end Rest
end ADM.Quantum.Motion.Moving
