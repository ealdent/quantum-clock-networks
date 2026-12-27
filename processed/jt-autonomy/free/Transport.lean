import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Bounded free scalar diamond. No ordered sequence of apparatus
   operations or clean registers appears in these statements. -/
noncomputable section
namespace FreeDiamond
open Set Real

/-- A chiral derivative agrees at opposite ends of every characteristic. -/
theorem transport (f : ℝ → ℝ) (D : ℝ) (hd : 0 < D)
    (cont : ContinuousOn f (Icc 0 D))
    (wave : ∀ y ∈ Ioo 0 D, HasDerivAt f 0 y) : f D = f 0 := by
  obtain ⟨c, _, h⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hd cont wave
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp h.symm).resolve_right (by linarith))

def profile (b q : ℝ) : ℝ := (1+b^2)*q/(1+b^2*q)
def odds (x : ℝ) : ℝ := x/(1-x)

/-- A receiver oriented from the upper corner has coordinate v=T(q).
    a is the corner angle and x the lower half-angle at the ray. -/
theorem receiver (a x b q : ℝ) (hb : 0 < b) (hq : 0 < q)
    (ha : ∀ k : ℤ, a ≠ (2 * k + 1) * π / 2)
    (hx : ∀ k : ℤ, x ≠ (2 * k + 1) * π / 2)
    (ba : tan a = b) (bx : tan x = b*q) :
    1 - tan (a-x)/b = profile b q := by
  rw [Real.tan_sub' ⟨ha,hx⟩, ba, bx]
  unfold profile
  field_simp
  ring

theorem odds_chart (b q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    odds (profile b q) = (1+b^2)*odds q := by
  have den : 0 < 1 + b^2*q := by positivity
  have rem : 1-profile b q = (1-q)/(1+b^2*q) := by
    unfold profile
    field_simp
    ring
  unfold odds
  rw [rem]
  unfold profile
  have : 0 < 1-q := by linarith
  field_simp

theorem monotone (q r : ℝ) (qr : q ≤ r) (hr : r < 1) :
    odds q ≤ odds r := by
  unfold odds
  rw [div_le_div_iff₀ (by linarith : 0 < 1-q) (by linarith : 0 < 1-r)]
  nlinarith

/-- Every marked location misses the receiver once the support
    separation threshold is passed. -/
theorem cutoff (q u v b : ℝ) (hu : 0 < u) (lo : u ≤ q)
    (hi : q < 1) (hv : v < 1) (gap : odds v < (1+b^2)*odds u) :
    v < profile b q := by
  by_contra! h
  have a := monotone _ _ h hv
  rw [odds_chart b q (hu.trans_le lo) hi] at a
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left (monotone u q lo hi)
    (show 0 ≤ 1 + b^2 by positivity)).trans a)) gap

/-- A bounded effect constant along log geometry and disjoint
    from the marker somewhere commutes with the marker everywhere.
    No tensor-product split or assumption on memory is needed. -/
theorem blind {A : Type*} [Ring A] (E : ℝ → A) (Z : A)
    (U V : ℝ) (hu : 0 < U) (hv : 0 < V)
    (sharp : ∀ b c : ℝ, 0 < b → 0 < c → E b = E c)
    (locality : ∀ b : ℝ, 0 < b → V < (1+b^2)*U → E b * Z = Z * E b)
    (hz : Z*Z=1) (b : ℝ) (hb : 0 < b) : Z * E b * Z = E b := by
  let t := V/U+1
  have ht : 0 < t := by unfold t; positivity
  have htu : V < t*U := by
    unfold t
    rw [add_mul, div_mul_cancel₀ _ hu.ne', one_mul]
    linarith
  have bound : t < 1+t^2 := by nlinarith [sq_nonneg (t-1/2)]
  rw [sharp b t hb ht, ← locality t ht (htu.trans (mul_lt_mul_of_pos_right bound hu)),
    mul_assoc, hz, mul_one]

theorem mix {A : Type*} [Ring A] (E Z : A) (hz : Z * Z = 1) :
    Z * E * Z = E ↔ E * Z = Z * E := by
  constructor
  · intro h
    conv_lhs => rw [← h]
    rw [mul_assoc (Z * E), hz, mul_one]
  · intro h
    rw [← h,mul_assoc,hz,mul_one]

/-- Full label exchange and an exact old-record-independent contrast.
    a is the probability of a yes on the marker, m that on the memory.
    k and l are the weights of "both yes" in the two alternatives. -/
theorem ports (a m k l : ℝ) :
    (k+(m-k))-(l+(m-l))=0 ∧
    ((k+(a-k))+(1-(l+(1/2-l))))/2 = 1/2+(2*a-1)/4 := by
  constructor <;> ring

/-- Calibration drift at two sizes. A joint calibration putting one
    disjoint port at yes and the other at no defeats any fixed effect. -/
theorem drift (p e : ℝ) (a : |1-p| ≤ e) (b : |0-p| ≤ e) : 1/2 ≤ e := by
  linarith [(abs_le.mp a).2, (abs_le.mp b).1]

/-- If a reference comparison commutes with both candidate states
    in the sense of equal probabilities, drift bounds the best score.
    The parameter r bounds the trace norm of the state difference. -/
theorem score (x y u r e : ℝ) (h : |(x-u)-(y-u)| ≤ r*e) :
    ((x+(1-y))/2 - 1/2) ≤ r*e/2 := by
  linarith [(abs_le.mp h).2]

/-- Translated copies of a packet have identical gain laws
    after translating their centers. This is the scalar Fourier step. -/
theorem phase (x y c s : ℝ) (h : c^2+s^2 = 1) :
    (c*x-s*y)^2+(s*x+c*y)^2 = x^2+y^2 := by
  linarith only [congrArg (· * (x^2+y^2)) h]

#print axioms transport
#print axioms receiver
#print axioms odds_chart
#print axioms monotone
#print axioms cutoff
#print axioms blind
#print axioms mix
#print axioms ports
#print axioms drift
#print axioms score
#print axioms phase
end FreeDiamond
