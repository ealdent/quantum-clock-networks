import Formal.ClockResidentDisagree
import Formal.ClockResidentTrace

/-! The two scores can be collected together. Bound them for arbitrary
additional records and arbitrary phases before using any ideal-state
predictions. In particular this allows incoherent mixtures. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Side
open Finset Trace
variable {m : ℕ} [NeZero m] {R : Type} [Fintype R]

def otherBasis (F : Joint m R) : Joint m R := fun r => F r ∘ C

theorem mass_eq (F : Joint m R) : mass (otherBasis F) = mass F := by
  apply sum_congr rfl
  intro r _
  exact Equiv.sum_comp C (fun z => Complex.normSq (F r z))

def right (A : RecordRule (2*m)) (F : Joint m R) : ℝ := ∑ r, agreement A (F r)

def score (F : Joint m R) : ℝ := 2 * plusMass F - mass F

theorem score_sum (F : Joint m R) :
    score F = ∑ r, signal (F r) := by
  rw [score,plusMass,mass,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [Port.born,signal]
  ring

variable {A : RecordRule (2*m)} {F : Joint m R}

theorem records (ha : TestBlank A) (hf : ∀ r, Supported A (F r)) :
    |score F| ≤ q * right A F ∧
    |score (otherBasis F)| ≤ q * (mass F - right A F) := by
  rw [score_sum,score_sum,right,mass,← sum_sub_distrib,mul_sum,mul_sum]
  constructor
  · exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => (interval ha (hf r)).1)
  · exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => (interval ha (hf r)).2)

theorem scaled (ha : TestBlank A) (hf : ∀ r, Supported A (F r)) :
    score F = q * visibility A F := by
  simp only [score_sum,fun r => measured ha (hf r),visibility,mul_sum]

/-- Control both signs with a single two-component inequality. For
each underlying pair at most one of the two cross terms is present. -/
theorem budget (F : Joint m R) (A : RecordRule (2*m)) (g : Guess m R) :
    (|visibility A F| + |visibility (dressed A) (otherBasis F)|)^2 +
      (hits A F g - misses A F g)^2 ≤ (hits A F g + misses A F g)^2 := by
  apply disc
  intro r s
  have a : |visibility A F| + |visibility (dressed A) (otherBasis F)| ≤
      ∑ v, ∑ e, ∑ u, |cross (amp A (F v) e u false) (amp A (F v) e u true)| := by
    unfold visibility
    refine (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)).trans ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    refine (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)).trans ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    refine (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)).trans ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    by_cases h : aligned A e u
    · simp [h,disjoint e u h]
    · by_cases d : aligned (dressed A) e u <;> simp [h,d,otherBasis,rotated_amp]
  refine (mul_le_mul_of_nonneg_right (le_abs_self (r*s))
    (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans ?_
  refine (mul_le_mul_of_nonneg_left a (abs_nonneg _)).trans ?_
  simp only [misses,hits,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun v _ => sum_le_sum fun e _ => sum_le_sum fun u _ => ?_
  let z := amp A (F v) e u
  have p (l : ℝ) := sides z (g v e u) True l s
  rw [← abs_mul,abs_le]
  have h := p r
  have k := p (-r)
  simp only [if_true,neg_sq,neg_mul] at h k
  exact ⟨neg_le.mp k,h⟩

theorem joint (ha : TestBlank A) (hf : ∀ r, Supported A (F r)) (g : Guess m R) :
    2 * (|score F| + |score (otherBasis F)|)^2 + (2 * hits A F g - mass F)^2 ≤
      (mass F)^2 := by
  have hr (r : R) : Supported (dressed A) (otherBasis F r) := rotated (hf r)
  rw [scaled ha hf,scaled (dark ha) hr,abs_mul,abs_mul,abs_of_pos q_pos,← mul_add,
    mul_pow,show q^2 = 1/2 from (sq q).trans q_sq,← exhaust hf g]
  linarith only [budget F A g]

theorem invisible (ha : TestBlank A) (hf : ∀ r, Supported A (F r))
    (g : Guess m R) (h : hits A F g = mass F) :
    score F = 0 ∧ score (otherBasis F) = 0 := by
  have p := joint ha hf g
  rw [h] at p
  have a := abs_nonneg (score F)
  have b := abs_nonneg (score (otherBasis F))
  have q' : |score F| + |score (otherBasis F)| = 0 := by nlinarith
  exact ⟨abs_eq_zero.mp (by linarith),abs_eq_zero.mp (by linarith)⟩

end ClockNetwork.Resident.Ring.Side
