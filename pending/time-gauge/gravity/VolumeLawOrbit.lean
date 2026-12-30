import VolumeLawWords

/-! # An explicit quasi-invariant law on smooth ADM configurations
Run the four equally likely letters for a geometric number of steps
with stopping probability 1/2, starting from any seed probability.
Each original generator and its inverse has distortion at most eight.
-/
noncomputable section
namespace ADM.VolumeLaw
open Quantum MeasureTheory Set
open scoped ENNReal
attribute [local instance] cylinders
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 210000

variable {u : ℝ}

def advance (hu : |u| < 1) (ν : Measure Q) :=
  (ν.map (letter hu (false,false)) + ν.map (letter hu (false,true))) +
  (ν.map (letter hu (true,false)) + ν.map (letter hu (true,true)))

theorem advance_mass (hu : |u| < 1) (ν : Measure Q) : advance hu ν univ = 4 * ν univ := by
  simp only [advance,Measure.add_apply,Measure.map_apply (letter_measurable hu _) MeasurableSet.univ,
    preimage_univ]
  ring

theorem letter_le (hu : |u| < 1) (ν : Measure Q) (l : Letter) :
    ν.map (letter hu l) ≤ advance hu ν := by
  obtain ⟨i,b⟩ := l
  cases i <;> cases b
  · exact Measure.le_add_right (Measure.le_add_right le_rfl)
  · exact Measure.le_add_right (Measure.le_add_left le_rfl)
  · exact Measure.le_add_left (Measure.le_add_right le_rfl)
  · exact Measure.le_add_left (Measure.le_add_left le_rfl)

def walk (hu : |u| < 1) (ν : Measure Q) : ℕ → Measure Q
  | 0 => ν
  | n+1 => advance hu (walk hu ν n)

theorem walk_mass (hu : |u| < 1) (ν : Measure Q) [IsProbabilityMeasure ν] (n : ℕ) :
    walk hu ν n univ = 4^n := by
  induction n with
  | zero => rw [walk,measure_univ,pow_zero]
  | succ n ih => rw [walk,advance_mass,ih,pow_succ']

def weight (n : ℕ) : ℝ≥0∞ := 2⁻¹ * (8⁻¹)^n

theorem weight_succ (n : ℕ) : 8 * weight (n+1) = weight n := by
  rw [weight,pow_succ',mul_left_comm,ENNReal.mul_inv_cancel_left
    (by norm_num : (8:ℝ≥0∞) ≠ 0) (by norm_num)]
  rfl

def orbitLaw (hu : |u| < 1) (ν : Measure Q) :=
  Measure.sum fun n => weight n • walk hu ν n

theorem orbit_apply (hu : |u| < 1) (ν : Measure Q) (s : Set Q) :
    orbitLaw hu ν s = ∑' n, weight n * walk hu ν n s := by
  simp only [orbitLaw,Measure.sum_apply_of_countable,Measure.smul_apply,smul_eq_mul]

instance orbit_probability (hu : |u| < 1) (ν : Measure Q) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (orbitLaw hu ν) := by
  constructor
  have h : (8:ℝ≥0∞)⁻¹ * 4 = 2⁻¹ := by
    calc
      _ = 8⁻¹ * (8 * (2:ℝ≥0∞)⁻¹) := by
        rw [show (8:ℝ≥0∞) = 4*2 by norm_num, mul_assoc 4 2 (2:ℝ≥0∞)⁻¹,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num),mul_one]
      _ = _ := ENNReal.inv_mul_cancel_left (by norm_num) (by norm_num)
  rw [orbit_apply]
  simp only [walk_mass,weight,mul_assoc,← mul_pow,h,ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem dominates_seed (hu : |u| < 1) (ν : Measure Q) :
    (2⁻¹ : ℝ≥0∞) • ν ≤ orbitLaw hu ν := by
  have h := Measure.le_sum (fun n => weight n • walk hu ν n) 0
  simpa only [weight,pow_zero,mul_one,walk] using h

private theorem tail_le (f : ℕ → ℝ≥0∞) : (∑' n, f (n+1)) ≤ ∑' n, f n := by
  have ht : (∑' n : ℕ, f n) = f 0 + ∑' n : ℕ, f (n+1) := tsum_eq_zero_add' ENNReal.summable
  exact le_trans (le_add_left le_rfl) ht.ge

theorem letter_bound (hu : |u| < 1) (ν : Measure Q) (l : Letter) :
    (orbitLaw hu ν).map (letter hu l) ≤ (8 : ℝ≥0∞) • orbitLaw hu ν := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply (letter_measurable hu _) hs,orbit_apply,Measure.smul_apply,
    smul_eq_mul,orbit_apply,← ENNReal.tsum_mul_left]
  let f := fun n => 8 * (weight n * walk hu ν n s)
  calc
    _ ≤ ∑' n : ℕ, f (n+1) := by
      apply ENNReal.tsum_le_tsum
      intro n
      have h := (letter_le hu (walk hu ν n) l) s
      rw [Measure.map_apply (letter_measurable hu _) hs] at h
      dsimp only [f]
      rw [← mul_assoc,weight_succ,walk]
      exact mul_le_mul_of_nonneg_left h bot_le
    _ ≤ ∑' n, f n := tail_le f

#print axioms orbit_probability
#print axioms dominates_seed
#print axioms letter_bound
end ADM.VolumeLaw
