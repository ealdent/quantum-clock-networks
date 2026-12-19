import Formal.ClockDecoder

/-!
How many arrows are forced by visible records? Average over the full
state including the blank branch. The observation includes settings,
outputs and inactive flags only.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Records
open Token Program Circle Hands

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

def certified (n q : ℕ) [NeZero n] [Fact (2 < n)] [NeZero q] :=
  measured n q (parity (graph n)) (fun p x => inferred p (sent x))

def arrowMean (n : ℕ) : ℝ :=
  (2*(n:ℝ)-4)*(n.choose 2:ℝ)/3 / Circle.multiplicity n

omit [NeZero n] [Fact (2 < n)] in
theorem arrow_sum (n : ℕ) :
    (∑ k ∈ range n, (k:ℝ)*((k-1:ℕ):ℝ)) = (2*(n:ℝ)-4)*(n.choose 2:ℝ)/3 := by
  have h (k : ℕ) : (k:ℝ)*((k-1:ℕ):ℝ) = (k:ℝ)*k - k := by
    cases k <;> simp; ring
  simp only [h,sum_sub_distrib]
  rw [moment,← Nat.cast_sum,Finset.sum_range_id,← Nat.choose_two_right]
  ring

variable {q : ℕ} [NeZero q] (w : (n:ZMod q) ≠ 0)
include w

theorem balance :
    certified n q + measured n q (parity (graph n)) unclear = arrowMean n := by
  have c := calibrated w (fun k => ((k-1:ℕ):ℝ))
  simp only [Nat.zero_sub,Nat.cast_zero,zero_add,arrow_sum] at c
  rw [certified,arrowMean,← c,expand w,expand w,expand w,mean,mean,mean,
    ← add_div,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_add,accounting (legal (track n) z p),edge_count (legal (track n) z p)]

theorem yield_bounds :
    arrowMean n - 2 < certified n q ∧ certified n q ≤ arrowMean n := by
  have a := balance w
  have u := population_loss w
  have e : 0 ≤ measured n q (parity (graph n)) unclear := by
    unfold measured unclear
    apply sum_nonneg
    intro p _
    apply sum_nonneg
    intro y _
    apply mul_nonneg (Complex.normSq_nonneg _)
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  constructor <;> linarith

omit w [NeZero q] in
section
open Filter Topology

theorem inverse_size :
    Tendsto (fun k : ℕ => 1 / Circle.multiplicity k) atTop (𝓝 0) := by
  have t := (tendsto_one_div_atTop_nhds_zero_nat.pow 2).div volume_limit (by norm_num)
  simp only [zero_pow (by decide : 2 ≠ 0),zero_div] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k h
  have v := multiplicity_pos k
  have a : (k:ℝ) ≠ 0 := by exact_mod_cast h.ne'
  rw [Pi.div_apply]
  field_simp

theorem arrow_limit :
    Tendsto (fun k : ℕ => arrowMean k / (k:ℝ)) atTop (𝓝 (2/3)) := by
  have t := (((tendsto_const_nhds (x:=(2:ℝ))).sub
    (tendsto_one_div_atTop_nhds_zero_nat.const_mul 4)).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).sub inverse_size)).div_const 3
  simp only [mul_zero,sub_zero,mul_one] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k h
  have a : (k:ℝ) ≠ 0 := by exact_mod_cast h.ne'
  rw [arrowMean,Circle.multiplicity]
  field_simp
  ring

theorem certified_limit {N Q : ℕ → ℕ} [∀ k, NeZero (N k)] [∀ k, Fact (2 < N k)]
    [∀ k, NeZero (Q k)] (growth : Tendsto N atTop atTop)
    (defect : ∀ k, (N k:ZMod (Q k)) ≠ 0) :
    Tendsto (fun k => certified (N k) (Q k) / (N k:ℝ)) atTop (𝓝 (2/3)) := by
  have u := arrow_limit.comp growth
  have l := u.sub ((tendsto_one_div_atTop_nhds_zero_nat.comp growth).const_mul 2)
  simp only [mul_zero,sub_zero] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le l u (fun k => ?_) (fun k => ?_)
  · simp only [Function.comp_apply,mul_one_div,← sub_div]
    exact div_le_div_of_nonneg_right (yield_bounds (defect k)).1.le (by positivity)
  exact div_le_div_of_nonneg_right (yield_bounds (defect k)).2 (by positivity)
end

end ClockNetwork.Records
