import ModularTime.AreaVacuumScore
import ModularTime.AreaDatePolygon

/-! Absolutely continuous representatives with square-integrable speed. The
integral identity on subintervals is the only assumption relating u to v. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

open MeasureTheory
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : ℝ → E} {a b : ℝ}

def action (v : ℝ → E) := ∫ t in (0:ℝ)..1, ‖v t‖^2

theorem square_integral (ha : a < b)
    (hv : IntervalIntegrable v volume a b)
    (hs : IntervalIntegrable (fun x => ‖v x‖^2) volume a b) :
    ‖∫ x in a..b, v x‖^2 ≤ (b-a)*∫ x in a..b, ‖v x‖^2 := by
  let c := ∫ x in a..b, ‖v x‖
  have h1 : ‖∫ x in a..b, v x‖ ≤ c := intervalIntegral.norm_integral_le_integral_norm ha.le
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  have ht := intervalIntegral.integral_mono_on ha.le (hv.norm.const_mul (2*c*(b-a)))
    ((hs.const_mul ((b-a)^2)).add (intervalIntegrable_const (c:=c^2)))
    (fun t _ => by
      change 2*c*(b-a)*‖v t‖ ≤ (b-a)^2*‖v t‖^2+c^2
      linarith only [sq_nonneg (c-(b-a)*‖v t‖)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (hs.const_mul _) intervalIntegrable_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at ht
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
  dsimp [c] at *
  linarith only [ht]

structure Segment (u v : ℝ → E) : Prop where
  unit : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖u t‖ = 1
  int : IntervalIntegrable v volume 0 1
  square : IntervalIntegrable (fun x => ‖v x‖^2) volume 0 1
  path : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (∫ x in a..b, v x) = u b-u a

theorem Segment.cell (h : Segment u v) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ‖u a-u b‖^2 ≤ (b-a)*∫ x in a..b, ‖v x‖^2 := by
  have he : Set.uIcc a b ⊆ Set.uIcc (0:ℝ) 1 := by
    rw [Set.uIcc_of_le hab.le,Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc ha hb
  have hs := square_integral hab (h.int.mono_set he) (h.square.mono_set he)
  rwa [h.path a b ha hab.le hb,norm_sub_rev] at hs

def grid (n : ℕ) (i : ℕ) : ℝ := i/(n:ℝ)

theorem Segment.bound (h : Segment u v) {n : ℕ} (hn : 0 < n) :
    polygon n (fun i => u (grid n i)) ≤ action v := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha (i : ℕ) : 0 ≤ grid n i := by unfold grid; positivity
  have hb (i : ℕ) (hi : i < n) : grid n (i+1) ≤ 1 :=
    (div_le_one hn').mpr (by exact_mod_cast hi)
  have he (i : ℕ) : grid n (i+1)-grid n i = 1/(n:ℝ) := by
    simp [grid,add_div]
  have hl (i : ℕ) : grid n i < grid n (i+1) :=
    sub_pos.mp (by rw [he]; positivity)
  have hs := sum_le_sum (s:=range n) (fun i hi =>
    h.cell (ha i) (hl i) (hb i (mem_range.mp hi)))
  simp_rw [he] at hs
  have hj (i : ℕ) (hi : i < n) : IntervalIntegrable (fun x => ‖v x‖^2)
      volume (grid n i) (grid n (i+1)) := by
    apply h.square.mono_set
    rw [Set.uIcc_of_le (hl i).le,Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc (ha i) (hb i hi)
  rw [← mul_sum,intervalIntegral.sum_integral_adjacent_intervals hj] at hs
  have h0 : grid n 0 = 0 := by simp [grid]
  have h1 : grid n n = 1 := div_self hn'.ne'
  rw [h0,h1] at hs
  refine (mul_le_mul_of_nonneg_left hs hn'.le).trans_eq ?_
  unfold action
  field_simp

theorem Segment.angle (h : Segment u v) {c : ℝ} (hc : ⟪u 0,u 1⟫_ℝ ≤ c) :
    (arccos c)^2 ≤ action v := by
  refine (pow_le_pow_left₀ (arccos_nonneg _) (arccos_le_arccos hc) 2).trans ?_
  have hp : 0 ≤ action v := intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg _)
  apply fine_partitions hp
  intro n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hi (i : ℕ) (h' : i ≤ n) : ‖u (grid n i)‖ = 1 :=
    h.unit _ ⟨by unfold grid; positivity,(div_le_one hn').mpr (by exact_mod_cast h')⟩
  have he := polygon_bound hi (h.bound hn)
  simpa only [grid,Nat.cast_zero,zero_div,div_self hn'.ne',distAngle] using he

end ModularTime.Gowdy.HistoryReader.Date
