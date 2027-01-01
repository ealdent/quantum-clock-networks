import HorizontalGaugeMixed

/-! # Bounded rational test functions separating a negative velocity -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded


def mark (t y : ℝ) : ℝ := y/(1+t*y^2)
def factor (t y : ℝ) : ℝ := (1-t*y^2)/(1+t*y^2)^2
def decay (n : ℕ) : ℝ := ((1:ℝ)/2)^n

theorem decay_pos (n : ℕ) : 0 < decay n := by unfold decay; positivity

theorem mark_bound {t : ℝ} (ht : 0 < t) (y : ℝ) : |mark t y| ≤ 1 + 1/t := by
  rw [mark,abs_div,abs_of_pos (show 0 < 1+t*y^2 by positivity),div_le_iff₀ (by positivity)]
  have h : |y| ≤ 1+y^2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (y-1),sq_nonneg (y+1)]
  apply h.trans
  field_simp
  nlinarith [sq_nonneg (t*y)]

theorem factor_bound {t : ℝ} (ht : 0 < t) (y : ℝ) : |factor t y| ≤ 1 := by
  rw [factor,abs_div,abs_of_pos (by positivity : 0 < (1+t*y^2)^2),
    div_le_one (by positivity)]
  have h : 0 ≤ t*y^2 := by positivity
  apply le_trans (b:=1+t*y^2)
  · exact abs_le.mpr (by constructor <;> linarith)
  exact le_self_pow₀ (by linarith) (by decide)

theorem mark_continuous {t : ℝ} (ht : 0 < t) : Continuous (mark t) :=
  continuous_id.div (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))
    (fun y => by dsimp; positivity)

theorem factor_limit (y : ℝ) : Tendsto (fun n => factor (decay n) y) atTop (𝓝 1) := by
  have h : Tendsto decay atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht : ContinuousAt (fun t => factor t y) 0 := by
    unfold factor
    fun_prop (disch:=norm_num)
  simpa only [factor,zero_mul,add_zero,sub_zero,one_pow,div_one,Function.comp_def]
    using ht.tendsto.comp h

theorem mark_deriv {f : ℝ → ℝ} {t y : ℝ} (ht : 0 < t)
    (hf : HasDerivAt f y 0) :
    HasDerivAt (fun s => mark t (f s)) (factor t (f 0) * y) 0 := by
  have h := hf.div (((hf.pow 2).const_mul t).const_add 1) (by dsimp; positivity)
  convert h using 1
  simp only [factor,Pi.pow_def,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

#print axioms mark_bound
#print axioms factor_bound
#print axioms factor_limit
#print axioms mark_deriv
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal
