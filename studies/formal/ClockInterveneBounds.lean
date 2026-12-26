import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Two independent local phase commands on a system with one excitation. A
fixed shared contact returns a bit. The experiment asks whether it matches
the parity of the commands. Only the even command leaves the input unchanged.
Stationarity of that input under the contact implies r = p. The scalar
constraint used here follows from the coherent input and the Born rule.
-/
noncomputable section
namespace ClockNetwork.Intervene
open Real

def affinity (p q : ℝ) := √p * √q + √(1-p) * √(1-q)
def score (p q : ℝ) := (1-p+q)/2
def limit := 4 * √3 / 9
def ceiling := (1+limit)/2

/-- r = input occupation, p and q = final occupation for even and odd parity. -/
structure Compatible (r p q : ℝ) : Prop where
  r0 : 0 ≤ r
  r1 : r ≤ 1
  p0 : 0 ≤ p
  p1 : p ≤ 1
  q0 : 0 ≤ q
  q1 : q ≤ 1
  overlap : |1-2*r| ≤ affinity p q

variable {r p q : ℝ}

theorem flip_test (h : Compatible r p q) : Compatible (1-r) (1-p) (1-q) := by
  refine ⟨by linarith [h.r1], by linarith [h.r0], by linarith [h.p1],
    by linarith [h.p0], by linarith [h.q1], by linarith [h.q0], ?_⟩
  rw [show 1-2*(1-r) = -(1-2*r) by ring, abs_neg]
  simpa only [affinity, sub_sub_cancel, add_comm] using h.overlap

private theorem tangent {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 < a) (hab : a*b = 1) : 2*√x*√y ≤ a*x+b*y := by
  apply le_of_mul_le_mul_left _ ha
  have n := sq_nonneg (a*√x-√y)
  rw [sub_sq, mul_pow, sq_sqrt hx, sq_sqrt hy] at n
  linarith only [n, congrArg (fun v => v*y) hab]

theorem sqrt_three : (√3:ℝ)^2 = 3 := sq_sqrt (by norm_num)

/-- A supporting line at the best stationary point. -/
theorem support (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    affinity p q ≤ 1+4*√3/3+p-3*q := by
  have hi : (3:ℝ)/2 < √3 := by nlinarith [sqrt_three, sqrt_nonneg (3:ℝ)]
  have u := tangent (a := 1+2*√3/3) (b := 2*√3-3) hp hq
    (by linarith) (by nlinarith [sqrt_three])
  have v := tangent (a := 2*√3/3-1) (b := 2*√3+3)
    (sub_nonneg.mpr hp') (sub_nonneg.mpr hq') (by linarith) (by nlinarith [sqrt_three])
  unfold affinity
  linarith only [u,v]

theorem signed (h : Compatible r p q) :
    q - p ≤ limit + 2*(r-p)/3 := by
  unfold limit
  linarith only [support h.p0 h.p1 h.q0 h.q1, (abs_le.mp h.overlap).2]

/-- Even approximate stationarity suffices. No bound on hidden dimension. -/
theorem robust (h : Compatible r p q) {δ : ℝ} (drift : |r-p| ≤ δ) :
    |q-p| ≤ limit + 2*δ/3 := by
  rw [abs_le]
  constructor <;> linarith only [signed h, signed (flip_test h), (abs_le.mp drift).1,
    (abs_le.mp drift).2]

theorem stationary (h : Compatible p p q) : |q-p| ≤ limit := by
  simpa using robust h (show |p-p| ≤ 0 by simp)

theorem stationary_score (h : Compatible p p q) : score p q ≤ ceiling := by
  unfold score ceiling
  linarith [(abs_le.mp (stationary h)).2]

/-- The *exact* scalar restriction on an unknown incoming occupation.
The process construction accounts separately for attainability. -/
theorem interval (h : Compatible r p q) :
    (1-affinity p q)/2 ≤ r ∧ r ≤ (1+affinity p q)/2 := by
  constructor <;> linarith [(abs_le.mp h.overlap).1, (abs_le.mp h.overlap).2]

def minimumDrift (p q : ℝ) := max 0 ((|1-2*p| - affinity p q)/2)

theorem drift_floor (h : Compatible r p q) : minimumDrift p q ≤ |r-p| := by
  refine max_le (abs_nonneg _) ?_
  have a := abs_add_le (1-2*r) (2*(r-p))
  rw [show 1-2*r+2*(r-p) = 1-2*p by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at a
  linarith [h.overlap]

theorem perfect_drift (h : Compatible r 0 1) : r = 1/2 := by
  have a := interval h
  norm_num [affinity] at a
  linarith

/-- A detector with unbiased pooled outputs has a smaller stationary ceiling. -/
theorem balanced (h : Compatible p p q) (fair : p+q = 1) :
    |q-p| ≤ √2 / 2 := by
  have a := h.overlap
  rw [affinity, show 1-p = q by linarith, show 1-q = p by linarith,
    show 1-2*p = q-p by linarith, mul_comm (√q), ← two_mul] at a
  have b := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs, mul_pow, mul_pow, sq_sqrt h.p0, sq_sqrt h.q0] at b
  have c : (2*|q-p|)^2 ≤ 2 := by
    rw [mul_pow, sq_abs]
    nlinarith [congrArg (fun x : ℝ => x^2) fair]
  linarith [le_sqrt_of_sq_le c]

end ClockNetwork.Intervene
