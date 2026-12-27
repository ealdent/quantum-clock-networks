import Formal.ClockTrialPair

/-!
Estimate the distance to an aligned ground wave before copying the
wall side. The logarithmic profile changes the sector probabilities
by a vanishing amount.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped Real

def errorSize (n : ℕ) :=
  1/Circle.multiplicity n + (1/height (n-1))^2

def offset (n : ℕ) :=
  (height (n-1))^2 + (triangles (n-1) + (n-1:ℕ) - 1 - height (n-1))/2

omit [NeZero q] in
theorem offset_sum (t : ZMod n) :
    ∑ j, (height (n-1) - level (Circle.choose t j).val.2)^2 = offset n := by
  have p : 2 < n := Fact.out
  have r : 0 < n-1 := by omega
  let H := height (n-1)
  have a (k) (h : k ∈ range n) :
      ∑ i ∈ range k, (height (n-1) - level (rowAt t k i))^2 =
        (k:ℝ) * H^2 - 2*H*((k:ℝ)*height k) + (k:ℝ)*height k ^ 2 := by
    have q (i) (hi : i ∈ range k) : (height (n-1) - level (rowAt t k i))^2 = (H-height k)^2 := by
      rw [Layer.level,Layer.count t (mem_range.mp h) (mem_range.mp hi)]
    rw [sum_congr rfl q,sum_const,card_range,nsmul_eq_mul]
    ring
  have c : (∑ k ∈ range n, (k:ℝ)) = triangles (n-1) := by
    rw [← Nat.cast_sum,sum_range_id,← Nat.choose_two_right,triangles_eq,Circle.multiplicity]
    ring
  have f := first_formula r
  have b := square_formula r
  rw [firstMoment,Nat.sub_add_cancel (by omega : 1 ≤ n)] at f
  rw [squareMoment,Nat.sub_add_cancel (by omega : 1 ≤ n)] at b
  rw [grading t (fun x => (height (n-1) - level x)^2),sum_congr rfl a,
    sum_add_distrib,sum_sub_distrib,← sum_mul,c,← mul_sum,f,b]
  rw [Layer.level,active_blank,card_empty,show height 0 = 0 from rfl]
  unfold offset H
  ring

omit [NeZero n] [NeZero q] [Fact (2 < n)] in
theorem offset_bound (p : 2 < n) :
    offset n / height (n-1)^2 * (1 / Circle.multiplicity n) ≤ errorSize n := by
  have d := more p
  have r := one_le (show 0 < n-1 by omega)
  have h := height_pos (show 0 < n-1 by omega)
  have b := multiplicity_pos n
  rw [errorSize,offset,triangles_eq,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  field_simp
  linarith

def coefficient (n : ℕ) : ℂ :=
  (√(normFactor n):ℂ) / ((height (n-1):ℂ) * (√(Circle.multiplicity n):ℂ))

omit [NeZero q] in
theorem shift (z : StateSpace n q) :
    (ideal n q - coefficient n • trial n q) z =
      (((height (n-1) - level z.2) / height (n-1) : ℝ):ℂ) * ideal n q z := by
  have h : 2 < n := Fact.out
  have a := height_pos (show 0 < n-1 by omega)
  have b := Real.sqrt_pos.mpr (norm_pos h)
  have c := Real.sqrt_pos.mpr (multiplicity_pos n)
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ideal,trial,climbed,fill,Wall.mode,seed,
    coefficient,Complex.ofReal_div,Complex.ofReal_sub]
  split
  · have a' := Complex.ofReal_ne_zero.mpr a.ne'
    have b' := Complex.ofReal_ne_zero.mpr b.ne'
    have c' := Complex.ofReal_ne_zero.mpr c.ne'
    field_simp
  simp

variable (e : (n:ZMod q) ≠ 0)
include e
theorem close :
    weight (ideal n q - coefficient n • trial n q) ≤ errorSize n := by
  have m : weight (ideal n q - coefficient n • trial n q) =
      offset n / height (n-1)^2 * weight (seed n q (Circle.multiplicity n)) := by
    apply sum_layers e _ (fun a => (height (n-1) - level a.2)^2 / height (n-1)^2)
      (fun r => Complex.normSq (seed n q (Circle.multiplicity n) r))
    · intro z k; rw [shift,ideal,filled _ _ k,mul_zero,map_zero]
    · intro c t x v
      rw [shift,ideal,value e _ _ v,Complex.normSq_mul,Complex.normSq_ofReal,← sq,div_pow]
    intro t
    rw [← sum_div,offset_sum t]
  rw [m,unit_seed (multiplicity_pos n)]
  exact offset_bound Fact.out

end ClockNetwork.Layer
