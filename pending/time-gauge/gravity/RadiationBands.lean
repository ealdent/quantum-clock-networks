import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
A bounded family of bands for one-particle Einstein–Rosen waves.
Units c = ℏ = 8G₃ = 1, following Barbero, Mena Marugán & Villaseñor,
gr-qc/0304047, §III.B.  The gravitational reduction is an external input.
The variable k is auxiliary energy.  The exact physical multiplier is H(k).
-/

noncomputable section

open Set
open scoped ComplexConjugate

namespace Radiation

def H (k : ℝ) : ℝ := 2 * (1 - Real.exp (-k / 2))

def rate (k : ℝ) : ℝ := Real.exp (-k / 2)

theorem H_deriv (k : ℝ) : HasDerivAt H (rate k) k := by
  unfold H rate
  convert (((((hasDerivAt_id' k).neg.div_const 2).exp).const_sub 1).const_mul 2) using 1
  simp only [Pi.neg_apply]
  ring

theorem energy_gap (k d : ℝ) : H (k + d) - H k = rate k * H d := by
  unfold H rate
  rw [show -(k + d) / 2 = -k / 2 + -d / 2 by ring, Real.exp_add]
  ring

theorem gap_strictly_below_classical (k : ℝ) {d : ℝ} (hd : 0 < d) :
    0 < H (k + d) - H k ∧ H (k + d) - H k < rate k * d := by
  rw [energy_gap]
  have hr : 0 < rate k := Real.exp_pos _
  have hl := Real.exp_lt_one_iff.mpr (show -d / 2 < 0 by linarith)
  have hu := Real.add_one_lt_exp (show -d / 2 ≠ 0 by linarith)
  exact ⟨mul_pos hr (by unfold H; linarith),
    mul_lt_mul_of_pos_left (by unfold H; linarith) hr⟩

variable {n : ℕ}

/-- Carrier factor (constant on a band). -/
def carrier (j : Fin n) : ℝ := (n + (j.val : ℝ)) / (2 * n)

/-- Common offset in the exponential coordinate. -/
def slope (n : ℕ) (x : ℝ) : ℝ := (2 * n - x) / (2 * n)

/-- An auxiliary energy chart, with x running over [0,1]. -/
def energy (j : Fin n) (x : ℝ) : ℝ := -2 * Real.log (carrier j * slope n x)

def base (j : Fin n) : ℝ := -2 * Real.log (carrier j)

def offset (n : ℕ) (x : ℝ) : ℝ := -2 * Real.log (slope n x)

lemma size_bound (j : Fin n) : 1 ≤ (n : ℝ) := by
  exact_mod_cast (show 1 ≤ n by have := j.isLt; omega)

lemma carrier_bounds (j : Fin n) : 1 / 2 ≤ carrier j ∧ carrier j < 1 := by
  have hn := size_bound j
  have hj : (j.val : ℝ) < n := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  unfold carrier
  constructor
  · rw [le_div_iff₀ (by linarith : 0 < 2 * (n : ℝ))]
    linarith
  · rw [div_lt_iff₀ (by linarith : 0 < 2 * (n : ℝ))]
    linarith

lemma slope_bounds (hn : 1 ≤ (n : ℝ)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    1 / 2 ≤ slope n x ∧ slope n x ≤ 1 := by
  obtain ⟨hx₀, hx₁⟩ := hx
  unfold slope
  constructor
  · rw [le_div_iff₀ (by linarith : 0 < 2 * (n : ℝ))]
    linarith
  · rw [div_le_iff₀ (by linarith : 0 < 2 * (n : ℝ))]
    linarith

lemma carrier_pos (j : Fin n) : 0 < carrier j := by linarith [(carrier_bounds j).1]

lemma slope_pos (hn : 1 ≤ (n : ℝ)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < slope n x := by linarith [(slope_bounds hn hx).1]

lemma split_energy (j : Fin n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    energy j x = base j + offset n x := by
  unfold energy base offset
  rw [Real.log_mul (carrier_pos j).ne' (slope_pos (size_bound j) hx).ne']
  ring

/-- All bands for all n lie in a single bounded interval of positive k. -/
theorem bounded_energy (j : Fin n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < energy j x ∧ energy j x ≤ 2 * Real.log 4 := by
  have hp := carrier_pos j
  have hs := slope_pos (size_bound j) hx
  have lo : 1 / 4 ≤ carrier j * slope n x := by
    convert mul_le_mul (carrier_bounds j).1 (slope_bounds (size_bound j) hx).1
      (by norm_num : (0 : ℝ) ≤ 1 / 2) hp.le using 1
    norm_num
  have hi : carrier j * slope n x < 1 :=
    (mul_le_of_le_one_right hp.le (slope_bounds (size_bound j) hx).2).trans_lt
      (carrier_bounds j).2
  have hlo := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 4) lo
  rw [one_div, Real.log_inv] at hlo
  have hhi := Real.log_neg (mul_pos hp hs) hi
  unfold energy
  constructor <;> linarith

/-- Distinct bands do not even touch at endpoints. -/
theorem disjoint_bands (i j : Fin n) (hij : i < j) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    energy j y < energy i x := by
  have hn := size_bound j
  have hdiff : (i.val : ℝ) + 1 ≤ j.val := by
    exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  have hsmall : (j.val : ℝ) < n := by exact_mod_cast j.isLt
  have hstep : carrier i < carrier j * slope n y := by
    unfold carrier slope
    have hpos : 0 < 2 * (n : ℝ) := by linarith
    rw [div_mul_div_comm, div_lt_div_iff₀ hpos (mul_pos hpos hpos)]
    have hy' := mul_le_mul_of_nonneg_left hy.2
      (show 0 ≤ (n : ℝ) + j.val by positivity)
    have hdiff' := mul_le_mul_of_nonneg_left hdiff hpos.le
    nlinarith
  have h := Real.log_lt_log (mul_pos (carrier_pos i) (slope_pos hn hx))
    ((mul_le_of_le_one_right (carrier_pos i).le (slope_bounds hn hx).2).trans_lt hstep)
  unfold energy
  linarith

/-- The exponential dispersion becomes affine on each chart, with a different slope. -/
theorem band_H (j : Fin n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    H (energy j x) = 2 * (1 - carrier j * slope n x) := by
  unfold H energy
  rw [show -(-2 * Real.log (carrier j * slope n x)) / 2 =
    Real.log (carrier j * slope n x) by ring,
    Real.exp_log (mul_pos (carrier_pos j) (slope_pos (size_bound j) hx))]

/-- Physical time of sample m. -/
def tick (n : ℕ) (m : ℤ) : ℝ := 4 * Real.pi * n ^ 2 * m

/-- Standard Schrödinger phase with minus sign. -/
def phase (a : ℝ) : ℂ := Complex.exp ((-a : ℝ) * Complex.I)

@[simp] lemma phase_zero : phase 0 = 1 := by simp [phase]

@[simp] lemma norm_phase (a : ℝ) : ‖phase a‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  ring_nf

lemma phase_conj (a : ℝ) : conj (phase a) = phase (-a) := by
  unfold phase
  rw [← Complex.exp_conj]
  simp

lemma phase_turn (m : ℤ) : phase (m * (2 * Real.pi)) = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I (-m) using 2
  push_cast
  ring

def mode (r : ℤ) (x : ℝ) : ℂ := phase (r * (2 * Real.pi) * x)

def freq (j : Fin n) (m : ℤ) : ℤ := m * (n + (j.val : ℤ))

def physical (t : ℝ) (j : Fin n) (x : ℝ) : ℂ := phase (t * H (energy j x))

def auxiliary (T : ℝ) (j : Fin n) (x : ℝ) : ℂ := phase (T * energy j x)

theorem auxiliary_product (T : ℝ) (j : Fin n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    auxiliary T j x = phase (T * base j) * phase (T * offset n x) := by
  rw [auxiliary, split_energy j hx, mul_add, phase_add]

/-- No continuum approximation. At a sample, each physical phase is a Fourier mode. -/
theorem physical_mode (j : Fin n) (m : ℤ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    physical (tick n m) j x = mode (freq j m) x := by
  have hn : (n : ℝ) ≠ 0 := by linarith [size_bound j]
  rw [physical, band_H j hx]
  have halg : tick n m * (2 * (1 - carrier j * slope n x)) =
      ((2 * m * n * ((n : ℤ) - j.val) : ℤ) : ℝ) * (2 * Real.pi) +
      (freq j m : ℝ) * (2 * Real.pi) * x := by
    unfold tick carrier slope freq
    push_cast
    field_simp
    ring
  rw [halg, phase_add, phase_turn, one_mul]
  rfl

end Radiation

#print axioms Radiation.H_deriv
#print axioms Radiation.gap_strictly_below_classical
#print axioms Radiation.bounded_energy
#print axioms Radiation.disjoint_bands
#print axioms Radiation.auxiliary_product
#print axioms Radiation.physical_mode
