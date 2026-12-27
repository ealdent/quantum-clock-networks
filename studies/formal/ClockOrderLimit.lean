import Formal.ClockOrderErase
import Formal.ClockPeak
import Formal.ClockGapLimit

/-!
The order-only score tends to 2√2. Allowing the receiver to retune
its axes gives the exact threshold for partial order dephasing within
this measurement family, while keeping both trials and failures.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrderBell
open Token Circle

open Filter Topology
open scoped Real

def scoreAt (v : Fresh.Axes) (b : ℝ) (n : ℕ) :=
  2 * (v.c * zzRate n + v.s * b * xxRate n)

def peak (b : ℝ) (n : ℕ) := 2 * Fresh.radial (zzRate n) (b * xxRate n)

theorem sign_positive {n : ℕ} (a : 2 < n) : 0 < zzRate n := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have d : 2 < Circle.multiplicity n := by
    rw [Circle.multiplicity]
    nlinarith [choose_two n]
  rw [zzRate,sub_pos,div_lt_iff₀ (multiplicity_pos n),one_mul]; exact d

def exchangeAxes (v : Fresh.Axes) : Fresh.Axes := ⟨v.s,v.c,by rw [add_comm,v.unit]⟩

theorem optimum (b : ℝ) (n : ℕ) : ∀ v, scoreAt v b n ≤ peak b n := by
  intro v
  rw [scoreAt,peak,mul_assoc v.s,add_comm]
  exact mul_le_mul_of_nonneg_left (Fresh.maximum (exchangeAxes v) (zzRate n) (b * xxRate n)) (by norm_num)

def tuned (b : ℝ) (n : ℕ) [Fact (2 < n)] :=
  exchangeAxes (Fresh.align (sign_positive (n:=n) Fact.out) (b * xxRate n))

theorem attained (b : ℝ) (n : ℕ) [Fact (2 < n)] :
    scoreAt (tuned b n) b n = peak b n := by
  rw [scoreAt,peak,mul_assoc (tuned b n).s,add_comm,tuned,exchangeAxes]
  exact congrArg ((2:ℝ) * ·) (Fresh.aligned (sign_positive (n:=n) Fact.out) (b * xxRate n))

theorem cutoff (b : ℝ) (n : ℕ) :
    2 < peak b n ↔ 1 < zzRate n ^ 2 + (b * xxRate n)^2 := by
  have d := Real.sqrt_nonneg ((zzRate n)^2+(b*xxRate n)^2)
  rw [peak,← Fresh.radial_sq]
  change 0 ≤ Fresh.radial (zzRate n) (b * xxRate n) at d
  constructor <;> intro k <;> nlinarith

theorem six_threshold {b : ℝ} (p : 0 ≤ b) :
    2 < peak b 6 ↔ √(3/5) < b := by
  rw [cutoff,Real.sqrt_lt (by norm_num) p]
  norm_num [zzRate,xxRate,Circle.multiplicity,Nat.choose]
  constructor <;> intro a <;> nlinarith

theorem zz_limit : Tendsto zzRate atTop (𝓝 1) := by
  have h := tendsto_one_div_atTop_nhds_zero_nat
  have k := (((h.pow 2).const_mul 2).div volume_limit (by norm_num))
  norm_num at k
  have a := (tendsto_const_nhds (x:=(1:ℝ))).sub k
  rw [sub_zero] at a
  refine a.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold zzRate
  have b := multiplicity_pos n
  simp only [Pi.div_apply]
  field_simp

theorem xx_limit : Tendsto xxRate atTop (𝓝 1) := by
  have k := tendsto_one_div_atTop_nhds_zero_nat.div volume_limit (by norm_num)
  rw [zero_div] at k
  have a := (tendsto_const_nhds (x:=(1:ℝ))).sub k
  rw [sub_zero] at a
  refine a.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold xxRate
  have b := multiplicity_pos n
  simp only [Pi.div_apply]
  field_simp

theorem score_limit : Tendsto signal atTop (𝓝 (2*√2)) := by
  have h := ((zz_limit.const_mul equalAxes.c).add (xx_limit.const_mul equalAxes.s)).const_mul 2
  rw [show 2 * (equalAxes.c * 1 + equalAxes.s * 1) = 2*√2 by unfold equalAxes; dsimp; ring] at h
  exact h.congr' (Eventually.of_forall value)

theorem peak_limit (b : ℝ) : Tendsto (peak b) atTop (𝓝 (2*√(1+b^2))) := by
  have h := (((zz_limit.pow 2).add ((xx_limit.const_mul b).pow 2)).sqrt).const_mul 2
  rw [one_pow,mul_one] at h
  exact h

theorem survives {b : ℝ} (a : 0 < b) : ∀ᶠ n in atTop, 2 < peak b n := by
  refine (peak_limit b).eventually (lt_mem_nhds ?_)
  have d := Real.sqrt_nonneg (1+b^2)
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1+b^2 by positivity),sq_pos_of_pos a]

end ClockNetwork.OrderBell
