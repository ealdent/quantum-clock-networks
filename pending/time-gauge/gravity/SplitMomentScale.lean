import SplitMomentBase
import SplitRecovery
import SplitRepeatSymbol

/-! # Conversion of the fluctuation scale to the original ADM generators -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Cost
open SplitWick.Wave.Cube (Frequency side)
variable {n : ℕ}

open Recovery

def speed (j : ℕ) := (Real.sqrt (count (W.index j)))^9 / 32

theorem count_top : Tendsto (fun j => count (W.index j)) atTop atTop := by
  have h : Tendsto (fun j => (side j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Wave.Cube.side_tendsto
  exact (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp h

theorem root_top : Tendsto (fun j => Real.sqrt (count (W.index j))) atTop atTop := by
  apply tendsto_atTop_mono _ Cloud.t_top
  intro j
  apply Real.sqrt_le_sqrt
  change count (W.index j)/2 ≤ _
  linarith [count_pos (W.index j)]

theorem speed_top : Tendsto speed atTop atTop := by
  unfold speed
  simp only [div_eq_mul_inv,mul_comm _ (32:ℝ)⁻¹]
  exact Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<(32:ℝ)⁻¹)
    ((tendsto_pow_atTop (by decide : 9 ≠ 0)).comp root_top)

theorem speed_pos (j : ℕ) : 0 < speed j := by
  have h := count_pos (W.index j)
  unfold speed
  positivity

theorem speed_factor (j : ℕ) :
    speed j * Real.sqrt (count (W.index j)) = Cloud.t j ^ 10 := by
  have he : Cloud.t j ^ 2 = count (W.index j)/2 :=
    Real.sq_sqrt (by positivity)
  rw [speed,div_mul_eq_mul_div,←pow_succ,show 9+1=2*5 by rfl,pow_mul,
    Real.sq_sqrt (count_pos _).le,show 10=2*5 by rfl,pow_mul,he]
  ring

theorem local_weight (n : ℕ) (f : R) (x : Site n) :
    (expand n (normal f) x).wick (W.system n Slot) =
      (sample n f x:ℂ) • (expand n (.add kinetic potential) x).wick (W.system n Slot) := by
  rw [←Block.wick_scale]
  apply Repeat.wick_ext
  intro z
  rw [Block.eval_scale,eval_expand,eval_expand]
  rfl

theorem A_eq (f : R) : A f = rescale speed (W.action (normal f)) := by
  funext j
  have he : (Real.sqrt (count (W.index j)):ℂ)⁻¹ * ((Cloud.t j:ℂ)⁻¹ ^10) =
      (speed j:ℂ)⁻¹ * ((count (W.index j))⁻¹:ℝ) := by
    rw [inv_pow,Complex.ofReal_inv,←Complex.ofReal_pow,←speed_factor,Complex.ofReal_mul]
    have hsq := congrArg Complex.ofReal (Real.sq_sqrt (count_pos (W.index j)).le)
    rw [Complex.ofReal_pow] at hsq
    rw [mul_inv_rev,←hsq]
    ring
  simp only [A,cell,rescale,W.action,grid,Block.wick_scale,Block.wick_collect,local_weight,
    Finset.smul_sum,smul_smul]
  apply sum_congr rfl
  intro x _
  rw [mul_comm (sample (W.index j) f x:ℂ),←mul_assoc,he,mul_assoc]

theorem symmetric (f : R) : Energy.Symmetric (A f) := by
  rw [A_eq]
  exact symmetric_rescale (W.symmetric _) _

theorem centered (f : R) : Centered (A f) := by
  rw [A_eq]
  exact centered_rescale (W.converges _) speed_top

#print axioms count_top
#print axioms root_top
#print axioms speed_top
#print axioms speed_pos
#print axioms speed_factor
#print axioms local_weight
#print axioms A_eq
#print axioms symmetric
#print axioms centered

end ADM.Split.Moment
