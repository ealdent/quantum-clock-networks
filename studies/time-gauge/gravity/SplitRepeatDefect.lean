import SplitRepeatEven

/-! # Detecting a nonclassical third constraint in fixed matrix elements -/
noncomputable section
namespace ADM.Split.Repeat
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM
open SplitWick.Wave.Cube (scale frame Frequency side)
variable {n : ℕ}

variable {A : Type} [Ring A] [Algebra ℂ A]
    {F : Family (Addr n Slot) A} {Z : A} (h : Varies F Z (diagStep n))
include h

theorem drift_p (x : Cell n) (i j : I) :
    act Z (tensor F x true i j) = 0 := by
  rw [tensor,map_smul,map_add,h,h]
  simp [diagStep]

theorem drift_q (x : Cell n) (i j : I) :
    act Z (tensor F x false i j) = ((delta i j:ℝ):ℂ) • (1:A) := by
  rw [tensor,map_smul,map_add,h,h]
  simp only [diagStep,Bool.false_eq_true,↓reduceIte,delta_sym j i]
  module

theorem drift_same (a : Cell n) : act Z ((hop a).wick F) = act Z ((hop (0:Cell n)).wick F) := by
  simp only [hop,Block.wick_scale,Block.wick_collect,map_smul,map_sum,pair_action,
    act_mul,drift_p h,drift_q h,zero_mul]

theorem stationary (a : Cell n → ℝ) (ha : ∑ x, a x = 0) :
    act Z ((kernel a).wick F) = 0 := by
  simp only [kernel,Block.wick_collect,Block.wick_scale,map_sum,map_smul,drift_same h,
    ←Finset.sum_smul,←Complex.ofReal_sum,ha,Complex.ofReal_zero,zero_smul]
omit h

def tested (Y : End) : ℂ := vacuum ((act shiftTrace)^[8] Y)
def nested (X Y : End) : End := act X (act X Y)
def uniform (j : ℕ) := W.action (normal 1) j

/-- A fixed linear combination of matrix elements of the three actual
operators. No continuum product or choice of self-adjoint extension enters. -/
theorem double_trace (j : ℕ) (a : Cell (W.index j) → ℝ) (ha : ∑ x, a x = 0) :
    tested (nested (transport a) (uniform j)) =
      (Nat.factorial 8:ℂ) * ((9/4:ℂ) * count (W.index j) * noise a) := by
  have hh : act shiftTrace (transport a) = 0 := stationary (trace_system j) a ha
  rw [tested,nested,act_iter hh,act_iter hh,uniform,trace_eight,map_smul,map_smul,map_smul,
    smul_eq_mul,←twice_eq,kernel_square]

theorem double_trace_zero (j : ℕ) (a : Cell (W.index j) → ℝ) (ha : ∑ x, a x = 0) :
    tested (nested (transport a) (uniform j)) = 0 ↔ ∀ x, a (-x) = -a x := by
  rw [double_trace j a ha,←noise_zero]
  have hc := (count_pos (W.index j)).ne'
  simp [hc, Nat.factorial_ne_zero]

#print axioms drift_p
#print axioms drift_q
#print axioms drift_same
#print axioms stationary
#print axioms double_trace
#print axioms double_trace_zero

end ADM.Split.Repeat
