import TorusGravitonSequenceScript

/-! # Calibration of a single bit and its classical decoder -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Sequence
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick.Infinite (End)
open Sample (Hilbert signal)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {v w x y : Hilbert} {M : End}
  {a b d δ ε t s h T : ℝ} {n : ℕ}


def bit (j : Bool) : ℝ := if j then 1 else -1
def mean (t : ℝ) := Real.sin (signal t)
def coin (t : ℝ) (j : Bool) := ‖character (signal t) j‖^2

theorem coin_nonneg (t : ℝ) (j) : 0 ≤ coin t j := sq_nonneg _
theorem coin_sum (t : ℝ) : ∑ j, coin t j = 1 := character_unit _

theorem bit_mean (t : ℝ) : ∑ j, coin t j * bit j = mean t := by
  rw [Fintype.sum_bool]
  change ‖(Real.cos (theta (signal t)):ℂ)‖^2 * 1 +
    ‖(Real.sin (theta (signal t)):ℂ)‖^2 * (-1) = Real.sin (signal t)
  rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
    ← Real.cos_pi_div_two_sub (signal t),show Real.pi/2-signal t = 2*theta (signal t) by unfold theta; ring,
    Real.cos_two_mul]
  linarith [Real.cos_sq_add_sin_sq (theta (signal t))]

theorem centered (t : ℝ) : ∑ j, coin t j * (bit j - mean t) = 0 := by
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,bit_mean,coin_sum,
    one_mul,sub_self]

theorem variance (t : ℝ) : ∑ j, coin t j * (bit j - mean t)^2 = 1 - mean t^2 := by
  have he (j : Bool) : coin t j * (bit j - mean t)^2 =
      coin t j - 2*mean t * (coin t j * bit j) + coin t j * mean t^2 := by
    cases j <;> norm_num [bit] <;> ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
    bit_mean,coin_sum]
  ring

theorem signal_bounded (t : ℝ) : |signal t| ≤ 1 := by
  rw [signal,abs_neg,Real.tanh_eq_sinh_div_cosh,abs_div,abs_of_pos (Real.cosh_pos _),
    div_le_iff₀ (Real.cosh_pos _),one_mul,abs_le]
  have h := Real.sinh_lt_cosh (-t)
  rw [Real.sinh_neg,Real.cosh_neg] at h
  exact ⟨by linarith,(Real.sinh_lt_cosh t).le⟩

private theorem sin_gap {r s : ℝ} (hr : |r| ≤ 1) (hs : |s| ≤ 1) (hrs : r ≤ s) :
    (1/2:ℝ)*(s-r) ≤ Real.sin s - Real.sin r := by
  have hl (x : ℝ) (hx : x ∈ interior (Icc (-1:ℝ) 1)) :
      1/2 ≤ deriv Real.sin x := by
    rw [(Real.hasDerivAt_sin x).deriv]
    have hb := abs_le.mpr (show x ∈ Icc (-1:ℝ) 1 from interior_subset hx)
    have h := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs,one_pow] at h
    linarith [Real.one_sub_sq_div_two_le_cos (x:=x)]
  exact (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv Real.continuous_sin.continuousOn
    (fun x _ => (Real.hasDerivAt_sin x).differentiableAt.differentiableWithinAt)
    hl r (abs_le.mp hr) s (abs_le.mp hs) hrs

theorem sin_sep {r s : ℝ} (hr : |r| ≤ 1) (hs : |s| ≤ 1) :
    |r-s| ≤ 2 * |Real.sin r - Real.sin s| := by
  rcases le_total r s with h|h
  · rw [abs_sub_comm r,abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm (Real.sin r)]
    linarith [sin_gap hr hs h,le_abs_self (Real.sin s - Real.sin r)]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith [sin_gap hs hr h,le_abs_self (Real.sin r - Real.sin s)]

def clamp (r : ℝ) := max (Real.sin (-1)) (min r (Real.sin 1))

private theorem inverse_exists (r : ℝ) :
    ∃ z : ℝ, z ∈ Icc (-1:ℝ) 1 ∧ Real.sin z = clamp r := by
  have hs : Real.sin (-1) ≤ Real.sin 1 := by
    linarith [sin_gap (r:=-1) (s:=1) (by norm_num) (by norm_num) (by norm_num)]
  exact intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) Real.continuous_sin.continuousOn
    (show clamp r ∈ Icc _ _ from ⟨le_max_left _ _,max_le hs (min_le_right _ _)⟩)

def inverse (r : ℝ) := (inverse_exists r).choose

theorem inverse_error (r : ℝ) (ha : |a| ≤ 1) : |inverse r - a| ≤ 2 * |r - Real.sin a| := by
  obtain ⟨h,h'⟩ : inverse r ∈ Icc (-1:ℝ) 1 ∧ Real.sin (inverse r) = clamp r :=
    (inverse_exists r).choose_spec
  refine (sin_sep (abs_le.mpr h) ha).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [h',clamp]
  have hl : Real.sin (-1) ≤ Real.sin a := by
    linarith [sin_gap (r:=-1) (by norm_num) ha (abs_le.mp ha).1,(abs_le.mp ha).1]
  have hu : Real.sin a ≤ Real.sin 1 := by
    linarith [sin_gap (s:=1) ha (by norm_num) (abs_le.mp ha).2,(abs_le.mp ha).2]
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le]
    apply le_max_of_le_right
    exact le_min (by linarith [neg_le_abs (r-Real.sin a)]) (by linarith [abs_nonneg (r-Real.sin a)])
  rw [sub_le_iff_le_add]
  exact max_le (by linarith [abs_nonneg (r-Real.sin a)])
    ((min_le_left _ _).trans (by linarith [le_abs_self (r-Real.sin a)]))

def calibrate (T r : ℝ) := Sample.decode T (inverse r)
def sensitivity (T : ℝ) := 2 * Real.cosh T ^ 2

theorem calibrate_error (r : ℝ) (ht : |t| ≤ T) :
    |calibrate T r - t| ≤ sensitivity T * |r - mean t| := by
  refine (Sample.decode_bound ht (inverse r)).trans ?_
  rw [sensitivity,mean,mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (inverse_error r (signal_bounded t)) (sq_nonneg _)

/-- Both outcomes have a uniform ideal probability floor. -/
theorem coin_floor (t : ℝ) (j : Bool) : 1/20 ≤ coin t j := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (signal_bounded t) 2
  rw [sq_abs,one_pow] at h
  have hc : 1/2 ≤ Real.cos (signal t) := by
    linarith [Real.one_sub_sq_div_two_le_cos (x:=signal t)]
  have hs : mean t ^ 2 ≤ 3/4 := by
    rw [mean]
    nlinarith [Real.sin_sq_add_cos_sq (signal t)]
  have h₁ := bit_mean t
  have h₂ := coin_sum t
  rw [Fintype.sum_bool] at h₁ h₂
  change coin t true * 1 + coin t false * (-1) = _ at h₁
  have hu : mean t ≤ 9/10 := by nlinarith [sq_nonneg (mean t-9/10)]
  have hl : -(9/10) ≤ mean t := by nlinarith [sq_nonneg (mean t+9/10)]
  cases j <;> linarith

#print axioms coin_floor
#print axioms bit_mean
#print axioms variance
#print axioms calibrate_error

end ADM.Quantum.Osgood.Pair.Sequence
