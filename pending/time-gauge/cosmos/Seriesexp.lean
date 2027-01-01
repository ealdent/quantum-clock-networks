import Seriesequation
import Mathlib.Analysis.SpecialFunctions.Exponential

/- **Series in the powers of one variable, and the series of an exponential.**

This file is a part of `Beginnings`. It gives the series of powers of the functions that the starts and the applications use: a function of one variable (`line`), the exponential of a real multiple of one variable (`fin_exp`, `val_exp`), and a vector times the exponential of a sum of complex multiples of the variables (`wave_series`).

**What is proved.** The size of a series in one variable is a sum over the powers of that variable (`size_line`), and so is its value (`val_line`). The series of an exponential has finite size at every radius and its value is the exponential.

**What this does not show.** Nothing about the equation. Quotients and roots of series are not treated. -/
namespace Seriesexp
open scoped ENNReal Nat
open Seriessize Seriesstep Seriesvalue Seriesequation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The series with one term: the constant `w`. -/
def dot (w : F) : (ι →₀ ℕ) → F := fun β => if β = 0 then w else 0

theorem val_dot (w : F) (x : ι → ℝ) : val (dot w) x = w := by
  unfold val
  rw [tsum_eq_single 0 fun β hβ => by rw [dot, if_neg hβ, smul_zero], dot, if_pos rfl]
  simp [mon]

omit [NormedSpace ℝ F] in
theorem fin_dot (r : ℝ) (w : F) : size r (dot w : (ι →₀ ℕ) → F) ≠ ⊤ := by
  unfold size
  rw [tsum_eq_single 0 fun β hβ => by rw [dot, if_neg hβ, enorm_zero, mul_zero]]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)

/-- The series in the powers of the variable `j` only: the term `a n` at the power `n`. -/
noncomputable def line (j : ι) (a : ℕ → F) : (ι →₀ ℕ) → F := fun β => if β = Finsupp.single j (β j) then a (β j) else 0

omit [Fintype ι] [NormedSpace ℝ F] in
theorem line_single (j : ι) (a : ℕ → F) (n : ℕ) : line j a (Finsupp.single j n) = a n := by
  simp [line]

theorem tot_line (j : ι) (n : ℕ) : tot (Finsupp.single j n) = n := by
  simp [tot, Finsupp.single_apply]

theorem mon_line (x : ι → ℝ) (j : ι) (n : ℕ) : mon x (Finsupp.single j n) = x j ^ n := by
  unfold mon
  rw [Finset.prod_eq_single j (fun i _ hi => by rw [Finsupp.single_apply, if_neg (Ne.symm hi), pow_zero]) (by simp), Finsupp.single_eq_same]

omit [Fintype ι] [NormedSpace ℝ F] in
theorem line_range (j : ι) (a : ℕ → F) {β : ι →₀ ℕ} (h : β ∉ Set.range fun n : ℕ => Finsupp.single j n) : line j a β = 0 := by
  rw [line, if_neg]
  exact fun e => h ⟨β j, e.symm⟩

omit [NormedSpace ℝ F] in
/-- The size of a series in one variable is a sum over the powers of that variable. -/
theorem size_line (r : ℝ) (j : ι) (a : ℕ → F) : size r (line j a) = ∑' n, ENNReal.ofReal (r ^ n) * ‖a n‖ₑ := by
  unfold size
  rw [← (Finsupp.single_injective j).tsum_eq (f := fun β => ENNReal.ofReal (r ^ tot β) * ‖line j a β‖ₑ) fun β hβ => by_contra fun hr => hβ (by dsimp only; rw [line_range j a hr, enorm_zero, mul_zero])]
  exact tsum_congr fun n => by rw [tot_line, line_single]

/-- The value of a series in one variable is a sum over the powers of that variable. -/
theorem val_line (j : ι) (a : ℕ → F) (x : ι → ℝ) : val (line j a) x = ∑' n, x j ^ n • a n := by
  unfold val
  rw [← (Finsupp.single_injective j).tsum_eq (f := fun β => mon x β • line j a β) fun β hβ => by_contra fun hr => hβ (by dsimp only; rw [line_range j a hr, smul_zero])]
  exact tsum_congr fun n => by rw [mon_line, line_single]

omit [NormedSpace ℝ F] in
/-- A series in one variable whose terms are not larger than those of an exponential has finite size at every radius. -/
theorem fin_line {r : ℝ} (hr : 0 ≤ r) (j : ι) {a : ℕ → F} {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (h : ∀ n, ‖a n‖ ≤ C * (M ^ n / n !)) : size r (line j a) ≠ ⊤ := by
  rw [size_line]
  have nn : ∀ n : ℕ, 0 ≤ C * ((r * M) ^ n / n !) := fun n => by positivity
  have le : ∑' n, ENNReal.ofReal (r ^ n) * ‖a n‖ₑ ≤ ∑' n : ℕ, ENNReal.ofReal (C * ((r * M) ^ n / n !)) := by
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (pow_nonneg hr n)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc r ^ n * ‖a n‖ ≤ r ^ n * (C * (M ^ n / n !)) := mul_le_mul_of_nonneg_left (h n) (pow_nonneg hr n)
      _ = C * ((r * M) ^ n / n !) := by rw [mul_pow]; ring
  rw [← ENNReal.ofReal_tsum_of_nonneg nn ((Real.summable_pow_div_factorial (r * M)).mul_left C)] at le
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top le

/-! ### The exponential of a real multiple of one variable -/

/-- The series of `A exp (c x_j)`. -/
noncomputable def expo (j : ι) (c A : ℝ) : (ι →₀ ℕ) → ℝ := line j fun n => A * (c ^ n / n !)

theorem fin_expo {r : ℝ} (hr : 0 ≤ r) (j : ι) (c A : ℝ) : size r (expo j c A) ≠ ⊤ :=
  fin_line hr j (abs_nonneg A) (abs_nonneg c) fun n => by
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]

theorem val_expo (j : ι) (c A : ℝ) (x : ι → ℝ) : val (expo j c A) x = A * Real.exp (c * x j) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ℝ (c * x j)).mul_left A
  rw [expo, val_line, Real.exp_eq_exp_ℝ, ← h.tsum_eq]
  exact tsum_congr fun n => by rw [smul_eq_mul, mul_pow]; ring

/-! ### A vector times the exponential of a sum of complex multiples of the variables -/

section
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The series of the operator that multiplies by `exp (z x_j)`. -/
noncomputable def wave (j : ι) (z : ℂ) : (ι →₀ ℕ) → W →L[ℝ] W := line j fun n => ((z ^ n / n ! : ℂ) • ContinuousLinearMap.id ℂ W).restrictScalars ℝ

theorem wave_apply (z : ℂ) (n : ℕ) (w : W) : (((z ^ n / n ! : ℂ) • ContinuousLinearMap.id ℂ W).restrictScalars ℝ) w = (z ^ n / n ! : ℂ) • w := rfl

theorem fin_wave {r : ℝ} (hr : 0 ≤ r) (j : ι) (z : ℂ) : size r (wave (W := W) j z) ≠ ⊤ :=
  fin_line hr j zero_le_one (norm_nonneg z) fun n => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [wave_apply, norm_smul, norm_div, norm_pow, Complex.norm_natCast, one_mul]

theorem val_wave [CompleteSpace W] {r : ℝ} (hr : 0 ≤ r) (j : ι) (z : ℂ) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ r) (w : W) : val (wave j z) x w = Complex.exp (z * x j) • w := by
  have s := sum_val hr (fin_wave (W := W) hr j z) hx
  have e : val (wave (W := W) j z) x w = ∑' β, (mon x β • wave (W := W) j z β) w := (ContinuousLinearMap.apply ℝ W w).map_tsum s
  have h := (NormedSpace.expSeries_div_hasSum_exp ℂ (z * x j)).smul_const w
  rw [e, Complex.exp_eq_exp_ℂ, ← h.tsum_eq]
  rw [← (Finsupp.single_injective j).tsum_eq (f := fun β => (mon x β • wave (W := W) j z β) w) fun β hβ => by_contra fun hr => hβ (by dsimp only; rw [wave, line_range j _ hr, smul_zero, ContinuousLinearMap.zero_apply])]
  refine tsum_congr fun n => ?_
  rw [mon_line, wave, line_single, ContinuousLinearMap.smul_apply, wave_apply, rc, smul_smul]
  congr 1
  push_cast
  rw [mul_pow]
  ring

/-- **The series of a vector times the exponential of a sum of complex multiples of the variables** has finite size at every radius. -/
theorem wave_series [CompleteSpace W] {r : ℝ} (hr : 0 ≤ r) (z : ι → ℂ) (w : W) (s : Finset ι) : ∃ u : (ι →₀ ℕ) → W, size r u ≠ ⊤ ∧ ∀ x : ι → ℝ, (∀ i, |x i| ≤ r) → val u x = Complex.exp (∑ j ∈ s, z j * x j) • w := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨dot w, fin_dot r w, fun x _ => by rw [val_dot, Finset.sum_empty, Complex.exp_zero, one_smul]⟩
  | insert j s hj ih =>
    obtain ⟨u, fu, vu⟩ := ih
    refine ⟨conv (wave j (z j)) u, fin_conv hr (fin_wave hr j (z j)) fu, fun x hx => ?_⟩
    rw [val_conv hr (fin_wave hr j (z j)) fu hx, val_wave hr j (z j) hx, vu x hx, smul_smul, ← Complex.exp_add, Finset.sum_insert hj]
end

#print axioms val_dot
#print axioms fin_dot
#print axioms line_single
#print axioms tot_line
#print axioms mon_line
#print axioms line_range
#print axioms size_line
#print axioms val_line
#print axioms fin_line
#print axioms fin_expo
#print axioms val_expo
#print axioms wave_apply
#print axioms fin_wave
#print axioms val_wave
#print axioms wave_series
end Seriesexp

#print axioms Seriesexp.wave_series
