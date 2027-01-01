import ModularTime.AreaDateFolding

/-! Energy at any point on the shortest arc under the optimal neighbor law.
The constants A and B allow any affine cost in squared sine with nonnegative slope. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

open intervalIntegral
variable {a b k t B : ℝ}

def angular (A B k z : ℝ) := (A+B*(sin z)^2)*(1+k*cos z)
def factor (a t z : ℝ) := (left a t)^2+(right a t)^2+2*left a t*right a t*cos z

theorem factor_one (ha : sin a ≠ 0) (t : ℝ) : factor a t a = 1 := by
  unfold factor
  linear_combination components ha t - (right a t)^2*sin_sq_add_cos_sq a

theorem weight_sign (ha : a ∈ Set.Ioo (0:ℝ) π) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ 2*left a t*right a t := by
  have hs := sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have hp : 0 ≤ t*a := mul_nonneg ht.1 ha.1.le
  have hq : t*a ≤ a := mul_le_of_le_one_left ha.1.le ht.2
  have hl : 0 ≤ sin ((1-t)*a) :=
    sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (sub_nonneg.mpr ht.2) ha.1.le)
      (by linarith only [hp,ha.2])
  have hr := sin_nonneg_of_nonneg_of_le_pi hp (hq.trans ha.2.le)
  unfold left right
  positivity

theorem price_arc (ha : a ∈ Set.Ioo (0:ℝ) π) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hk : 0 < k) (hm : 0 ≤ cos a) (hb : b ∈ Set.Icc (0:ℝ) π)
    (hkb : 0 ≤ 1+k*cos b) (hi : (∫ z in (0:ℝ)..b, centered k (cos a) z) = 0)
    (A : ℝ) (hB : 0 ≤ B) :
    (∫ z in (0:ℝ)..b, factor a t z * angular A B k z) ≤
      ∫ z in (0:ℝ)..b, angular A B k z := by
  have hs := (sin_pos_of_pos_of_lt_pi ha.1 ha.2).ne'
  have he : (fun z => factor a t z * angular A B k z) =
      fun z => angular A B k z + 2*left a t*right a t*
       (A*centered k (cos a) z+B*((sin z)^2*centered k (cos a) z)) := by
    funext z
    have hx : factor a t z = 1+2*left a t*right a t*(cos z-cos a) := by
      have hh := factor_one hs t
      unfold factor at *
      linarith only [hh]
    rw [hx]
    unfold angular centered
    ring
  have hp : Continuous (angular A B k) := by unfold angular; fun_prop
  have hc : Continuous (centered k (cos a)) := by unfold centered; fun_prop
  have hq := ((continuous_sin.pow 2).mul hc).intervalIntegrable
    (μ:=MeasureTheory.volume) (0:ℝ) b
  have hf := hc.intervalIntegrable (μ:=MeasureTheory.volume) (0:ℝ) b
  rw [he,integral_add (hp.intervalIntegrable _ _) (((hf.const_mul A).add
    (hq.const_mul B)).const_mul _),integral_const_mul,
    integral_add (hf.const_mul A) (hq.const_mul B),integral_const_mul,hi,mul_zero,
    zero_add,integral_const_mul]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (weight_sign ha ht)
    (mul_nonpos_of_nonneg_of_nonpos hB (covariance hk hm hb hkb hi)))

end ModularTime.Gowdy.HistoryReader.Date
