import LapseShellMixed
import LatticeTTNorm

/-! # The seven fixed ADM lapses and their high mode position tests -/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
open TorusSpace Quantum Quantum.LocalHessian
open Quantum.LatticeTT (mean_product d_sine d_cosine phase_quarter)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
namespace Torus

def wave (k : Index 3) : Lattice := fun i => k i

theorem angle (k : Index 3) (i : Fin 3) (x : Point) :
    phase (wave (next k i)) x = x i + phase (wave k) x := by
  simp [phase,wave,next,Pi.single_apply,add_mul,Finset.sum_add_distrib,ite_mul]
  ring

def modes : Waves 3 R where
  c k := cosine (wave k) 0
  s k := sine (wave k) 0
  C := cs
  S₁ := sn
  add_c k i := by
    apply eval_ext
    intro x
    simp only [map_sub,map_mul,sn_eval,cs_eval,sine_eval,cosine_eval,add_zero,angle,Real.cos_add]
  add_s k i := by
    apply eval_ext
    intro x
    simp only [map_add,map_mul,sn_eval,cs_eval,sine_eval,cosine_eval,add_zero,angle,Real.sin_add]
  sub_c k i := by
    apply eval_ext
    intro x
    simp only [map_add,map_mul,sn_eval,cs_eval,sine_eval,cosine_eval,add_zero,angle]
    rw [mul_comm (Real.cos _),mul_comm (Real.sin _),←Real.cos_sub,add_sub_cancel_left]
  sub_s k i := by
    apply eval_ext
    intro x
    simp only [map_sub,map_mul,sn_eval,cs_eval,sine_eval,cosine_eval,add_zero,angle]
    rw [mul_comm (Real.cos _),mul_comm (Real.sin (x i)),←Real.sin_sub,add_sub_cancel_left]
  circle k := by
    apply eval_ext
    intro x
    rw [map_add,map_mul,map_mul,sine_eval,cosine_eval,map_one,←pow_two,←pow_two,add_comm,Real.sin_sq_add_cos_sq]

theorem mode_bound {p : R} {k : Index 3} (h : Study.Mode modes k p) (x : Point) :
    |eval x p| ≤ 1 := by
  rcases h with rfl|rfl
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

theorem mode_grad {p : R} {k : Index 3} (h : Study.Mode modes k p)
    (i : I) (x : Point) : |eval x (chart.d i p)| ≤ height k := by
  have he : |(wave k i:ℝ)| ≤ height k := by
    have hk : k i ≤ rank k := Finset.single_le_sum (f:=k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [wave,Int.cast_natCast,Nat.abs_cast,height]
    exact (Nat.cast_le.mpr hk).trans (by linarith)
  rcases h with rfl|rfl
  · change |eval x (chart.d i (cosine (wave k) 0))| ≤ _
    rw [d_cosine,map_smul,smul_eq_mul,abs_mul,abs_neg,sine_eval]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans he
  · change |eval x (chart.d i (sine (wave k) 0))| ≤ _
    rw [d_sine,map_smul,smul_eq_mul,abs_mul,cosine_eval]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans he

theorem lapse_grad {N : R} {i : Fin 3} (h : N = modes.C i ∨ N = modes.S₁ i)
    (j : I) (x : Point) : |eval x (chart.d j N)| ≤ 1 := by
  change N = cs i ∨ N = sn i at h
  rcases h with rfl|rfl
  · rw [d_cs]
    split
    · simpa only [map_neg,abs_neg,sn_eval] using Real.abs_sin_le_one (x i)
    · simp
  · rw [d_sn]
    split
    · exact Real.abs_cos_le_one _
    · simp

theorem ortho {k l : Index 3} (hne : k ≠ l) (r : ℝ) :
    avg (sine (wave k) r * sine (wave l) r) = 0 := by
  have hd : wave k - wave l ≠ 0 := by
    intro hc
    exact hne (funext fun i => Int.ofNat_inj.mp (congrFun (sub_eq_zero.mp hc) i))
  have hp : wave k + wave l ≠ 0 := by
    intro hc
    apply hne
    funext i
    have ht := congrFun hc i
    simp only [wave,Pi.add_apply,Pi.zero_apply] at ht
    omega
  rw [mean_product,if_neg hd,if_neg hp]
  norm_num

theorem main_diagonal (k : Index 3) (r : ℝ) :
    avg (sine (wave k) r * sine (wave k) r) ≤ 1 := by
  rw [mean_product,sub_self,if_pos rfl]
  split
  · linarith [Real.cos_le_one (r-r),Real.neg_one_le_cos (r+r)]
  · linarith [Real.cos_le_one (r-r)]

end Torus
#print axioms Torus.mode_grad
#print axioms Torus.lapse_grad
#print axioms Torus.ortho
end ADM.LapseShell
