import GowdyProbeBatch

/-! # Two frequencies suffice, with a computable uniform error bound -/
noncomputable section
namespace ADM.Gowdy.Operator.Probe
open MeasureTheory Weyl Physical Renorm Product Filter UV Spectrum
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048
open ProbabilityTheory Calibration
open scoped ENNReal

namespace TwoMode


/-- Known bounds, used only to certify a finite design. The reference
area s may be anywhere above the lower bound. -/
structure Window (r M g s a t : ℝ) : Prop where
  positive : 0 < r
  separation : 0 < g
  reference : r ≤ s
  start : r ≤ a
  stop : r ≤ t
  start_le : a ≤ M
  stop_le : t ≤ M
  apart : g ≤ |t-a|

variable {r M g s a t u : ℝ} {i : ℕ}

def partner (i : ℕ) := 2*i + 1

theorem double (i : ℕ) : freq (partner i) = 2 * freq i := by
  simp only [freq,partner,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  ring

def duration (k x y : ℝ) := 2 * (2*y - x) / (3*k)
def inverseGap (k x y : ℝ) := (32*k/3) * (2*x - y)

def solve (d q : ℝ) : ℝ × ℝ :=
  let S := Real.sqrt (d^2 + 4*d/q)
  ((S-d)/2,(S+d)/2)

def decode (k x y : ℝ) := solve (duration k x y) (inverseGap k x y)

theorem cancels (i : ℕ) (a t : ℝ) :
    duration (freq i) (model a t i) (model a t (partner i)) = t-a ∧
    inverseGap (freq i) (model a t i) (model a t (partner i)) = 1/a-1/t := by
  have hp := (freq_pos i).ne'
  unfold duration inverseGap model
  rw [double]
  constructor <;> ring_nf <;> field_simp

def bias (r M : ℝ) := |meanBound r| * M
def D (C k : ℝ) := 2*C / k^3
def Q (C k : ℝ) := 32*C / k

theorem linear_error {C x y : ℝ}
    (h : |x-model a t i| ≤ C / freq i^2)
    (h' : |y-model a t (partner i)| ≤ C / freq i^2) :
    |duration (freq i) x y - (t-a)| ≤ D C (freq i) ∧
    |inverseGap (freq i) x y - (1/a-1/t)| ≤ Q C (freq i) := by
  have z := cancels i a t
  have hp := freq_pos i
  have hm {p q v w : ℝ} (h₁ : |p-v| ≤ C / freq i^2) (h₂ : |q-w| ≤ C / freq i^2) :
      |2*(p-v)-(q-w)| ≤ 3*(C / freq i^2) := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith
  constructor
  · rw [←z.1,duration,duration,←sub_div,show
      2*(2*y-x) - 2*(2*model a t (partner i)-model a t i) =
      2*(2*(y-model a t (partner i))-(x-model a t i)) by ring,
      abs_div,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num),
      abs_of_pos (show 0 < 3*freq i by positivity)]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hm h' h)
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ 3 * freq i)).trans
    exact le_of_eq (by unfold D; field_simp)
  · rw [←z.2,inverseGap,inverseGap,←mul_sub,show
      2*x-y-(2*model a t i-model a t (partner i)) =
      2*(x-model a t i)-(y-model a t (partner i)) by ring,
      abs_mul,abs_of_pos (show 0 < 32*freq i/3 by positivity)]
    apply (mul_le_mul_of_nonneg_left (hm h h') (by positivity : 0 ≤ 32*freq i/3)).trans
    exact le_of_eq (by unfold Q; field_simp)

namespace Window
variable (w : Window r M g s a t)
include w

theorem hs : 0 < s := w.positive.trans_le w.reference
theorem ha : 0 < a := w.positive.trans_le w.start
theorem ht : 0 < t := w.positive.trans_le w.stop
theorem hi : 0 < M := w.ha.trans_le w.start_le
theorem ne : t ≠ a := sub_ne_zero.mp (abs_pos.mp (w.separation.trans_le w.apart))
theorem width : |t-a| ≤ M :=
  abs_le.mpr ⟨by linarith [w.ht,w.start_le],by linarith [w.ha,w.stop_le]⟩

theorem model_error (i : ℕ) : |target s a t i - model a t i| ≤ bias r M / freq i^2 := by
  have h := integrated_mean_uniform (freq_ge i) w.positive w.reference w.start w.stop
  rw [integratedCounter_eq (freq_pos i) w.ha w.ht] at h
  exact h.trans (div_le_div_of_nonneg_right (mul_le_mul (le_abs_self _) w.width
    (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _))

theorem calibrated {x y : ℝ}
    (hx : |x-target s a t i| ≤ u / freq i^2)
    (hy : |y-target s a t (partner i)| ≤ u / freq i^2) :
    |duration (freq i) x y - (t-a)| ≤ D (bias r M + u) (freq i) ∧
    |inverseGap (freq i) x y - (1/a-1/t)| ≤ Q (bias r M + u) (freq i) := by
  have hb : 0 ≤ bias r M := mul_nonneg (abs_nonneg _) w.hi.le
  have hp := freq_pos i
  have h₂ := w.model_error (partner i)
  rw [double] at h₂
  apply linear_error
  · rw [add_comm,add_div]
    exact (abs_sub_le _ _ _).trans (add_le_add hx (w.model_error i))
  · rw [add_comm,add_div]
    exact (abs_sub_le _ _ _).trans (add_le_add hy
      (h₂.trans (div_le_div_of_nonneg_left hb (by positivity)
        (by nlinarith [sq_nonneg (freq i)]))))

end Window
#print axioms cancels
#print axioms linear_error
#print axioms Window.calibrated
end TwoMode
end ADM.Gowdy.Operator.Probe
