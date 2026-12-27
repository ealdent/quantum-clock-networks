import Formal.ClockResidentRates

/-! Keep an additional register with arbitrary finite alphabet. Its
label is available to a guesser who can also know the unordered edge
and all fixed hidden bits. Its content is *not* erased in the notebook
test. The two scores refer to alternative measurements. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Trace
open Finset ComplexConjugate
variable {m : ℕ} {R : Type} [Fintype R]

theorem young (x y : ℂ) (r s : ℝ) :
    r*s*cross x y ≤ r^2*Complex.normSq x + s^2*Complex.normSq y := by
  simp [cross,Complex.mul_re,Complex.normSq_apply]
  linarith only [sq_nonneg (r*x.re - s*y.re),sq_nonneg (r*x.im - s*y.im)]

theorem sides (z : Bool → ℂ) (t : Bool) (P : Prop) [Decidable P] (r s : ℝ) :
    r*s*(if P then cross (z false) (z true) else 0) ≤
      r^2*Complex.normSq (z t) + s^2*Complex.normSq (z (!t)) := by
  have sym (x y : ℂ) : cross x y = cross y x := by simp [cross,Complex.mul_re]; ring
  split
  · cases t
    · exact young _ _ r s
    · rw [sym]; exact young _ _ r s
  · rw [mul_zero]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
      (mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))

theorem disc (a b c : ℝ) (hc : ∀ r s : ℝ, r*s*c ≤ r^2*a + s^2*b) :
    c^2 + (a-b)^2 ≤ (a+b)^2 := by
  by_cases hb : b = 0
  · subst b
    have g := hc 1 0
    have v := hc c (a+1)
    nlinarith [sq_nonneg c]
  · have hp : 0 < b := lt_of_le_of_ne (by simpa using hc 0 1) (Ne.symm hb)
    have v := hc (2*b) c
    apply le_of_mul_le_mul_left _ hp
    linarith only [v]

abbrev Joint (m : ℕ) (R : Type) := R → Point (2*m) → ℂ
abbrev Guess (m : ℕ) (R : Type) := R → Edge m → Input m → Bool

def hits (A : RecordRule (2*m)) (F : Joint m R) (g : Guess m R) :=
  ∑ r, ∑ e, ∑ u, Complex.normSq (amp A (F r) e u (g r e u))

def misses (A : RecordRule (2*m)) (F : Joint m R) (g : Guess m R) :=
  hits A F (fun r e u => !g r e u)

def visibility (A : RecordRule (2*m)) (F : Joint m R) :=
  ∑ r, ∑ e, ∑ u, if aligned A e u then
    cross (amp A (F r) e u false) (amp A (F r) e u true) else 0

def mass (F : Joint m R) := ∑ r, Law.mass (F r)

variable {A : RecordRule (2*m)} {F : Joint m R}

theorem tradeoff (A : RecordRule (2*m)) (F : Joint m R) (g : Guess m R) :
    (visibility A F)^2 + (hits A F g - misses A F g)^2 ≤
    (hits A F g + misses A F g)^2 := by
  apply disc
  intro r s
  simp only [misses,hits,visibility,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun v _ => sum_le_sum fun e _ => sum_le_sum fun u _ => ?_
  exact sides (amp A (F v) e u) (g v e u) (aligned A e u) r s

variable [NeZero m]

theorem exhaust (hf : ∀ r, Supported A (F r)) (g : Guess m R) :
    hits A F g + misses A F g = mass F := by
  simp only [mass,fun r => total (hf r),misses,hits,← sum_add_distrib]
  refine sum_congr rfl fun v _ => sum_congr rfl fun e _ => sum_congr rfl fun u _ => ?_
  cases g v e u <;> simp [weight,add_comm]

def plusMass (F : Joint m R) := ∑ r, Law.mass (ports.plus (F r))

theorem statistics (ha : Dark A) (hf : ∀ r, Supported A (F r)) :
    2 * plusMass F - mass F = q * visibility A F := by
  rw [plusMass,mass,visibility,mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← measured (at_sites ha) (hf v),Port.born,signal]
  ring

theorem distinguish (ha : Dark A) (hf : ∀ r, Supported A (F r)) (g : Guess m R) :
    2 * (2 * plusMass F - mass F)^2 + (2 * hits A F g - mass F)^2 ≤ (mass F)^2 := by
  rw [statistics ha hf,mul_pow,show q^2 = 1/2 from (sq q).trans q_sq,
      ← exhaust hf g]
  linarith only [tradeoff A F g]

theorem normalized (ha : Dark A) (hf : ∀ r, Supported A (F r)) (h : mass F = 1)
    (g : Guess m R) :
    2 * (2 * plusMass F - 1)^2 + (2 * hits A F g - 1)^2 ≤ 1 := by
  simpa only [h,one_pow] using distinguish ha hf g

theorem perfect_copy (ha : Dark A) (hf : ∀ r, Supported A (F r))
    (g : Guess m R) (h : hits A F g = mass F) :
    2 * plusMass F = mass F := by
  have t := distinguish ha hf g
  rw [h] at t
  nlinarith [sq_nonneg (2 * plusMass F - mass F)]

theorem maximum (ha : Dark A) (hf : ∀ r, Supported A (F r))
    (h : 2 * plusMass F = (1+q) * mass F) (g : Guess m R) :
    2 * hits A F g = mass F := by
  have t := distinguish ha hf g
  rw [h,show (1+q) * mass F - mass F = q * mass F by ring,
      mul_pow,show q^2 = 1/2 from (sq q).trans q_sq] at t
  nlinarith [sq_nonneg (2 * hits A F g - mass F)]

end ClockNetwork.Resident.Ring.Trace
