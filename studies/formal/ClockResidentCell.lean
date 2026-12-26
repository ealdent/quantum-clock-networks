import Formal.ClockResidentTrace

/-! An observer-only check. Retain just a test flag and the decoded
parity in its cell. Permit a completely different environment, with no
assumption that the hidden lamp label survived. R lists the joint
outcomes of the other registers, refined to amplitudes if needed. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Cell
open Finset ComplexConjugate

structure Pages (R : Type) where
  dark : R → ℂ
  off : R → ℂ
  lit : R → ℂ

variable {R : Type} [Fintype R] (P : Pages R)

/-- Three possible words, in the order dark, lit reporting off, lit
reporting on. The excluded fourth word is dark with parity one. Use
unnormalized weight four so a dark page and the lit pages have equal
total weight two. -/
def balanced := Law.mass P.dark = 2 ∧ Law.mass P.off + Law.mass P.lit = 2

def residual (r : R) := P.dark r - (P.off r + P.lit r)

/-- The Born probability of the direction (1,-1,-1) / √3 in this
normalization. Its numerator is a sum of squared moduli. -/
def reject := Law.mass (residual P) / 12

theorem null_iff : reject P = 0 ↔ ∀ r, P.dark r = P.off r + P.lit r := by
  rw [reject,div_eq_zero_iff]
  simp [Law.zero_mass,funext_iff,residual,sub_eq_zero]

def rightAt (g : R → Bool) (r : R) :=
  if g r then Complex.normSq (P.off r) + Complex.normSq (P.lit r)
  else Complex.normSq (P.dark r)

/-- Frequency of identifying the readable flag. True guesses lit. -/
def guess (g : R → Bool) := (∑ r, rightAt P g r)/4

def hit (p : R → Bool) (r : R) :=
  if p r then Complex.normSq (P.lit r) else Complex.normSq (P.off r)

def miss (p : R → Bool) (r : R) :=
  if p r then Complex.normSq (P.off r) else Complex.normSq (P.lit r)

/-- Success at predicting the answer on the lit half. This read and
the flag guess must be functions of the same joint outcome. -/
def accuracy (p : R → Bool) := (∑ r, hit P p r)/2

def signed (g : R → Bool) (r : R) :=
  if g r then -cross (P.off r) (P.lit r) else cross (P.off r) (P.lit r)

theorem hit_total (h : balanced P) (p : R → Bool) :
    (∑ r, hit P p r) + (∑ r, miss P p r) = 2 := by
  rw [← h.2,Law.mass,Law.mass,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  cases e : p r <;> simp [hit,miss,e,add_comm]

theorem signed_estimate (h : balanced P) (p g : R → Bool) :
    (∑ r, signed P g r)^2 + (4 * accuracy P p - 2)^2 ≤ 4 := by
  have t : (∑ r, signed P g r)^2 +
      ((∑ r, hit P p r) - ∑ r, miss P p r)^2 ≤
      ((∑ r, hit P p r) + ∑ r, miss P p r)^2 := by
    apply Trace.disc
    intro a b
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    have k (x : ℝ) := Trace.sides (fun t => if t then P.lit r else P.off r) (p r) True x b
    cases e : p r <;> cases f : g r <;>
      simpa [signed,hit,miss,e,f,neg_sq,neg_mul] using
        k (if g r then -a else a)
  rw [hit_total P h p] at t
  have e : (∑ r, hit P p r) - ∑ r, miss P p r = 4 * accuracy P p - 2 := by
    unfold accuracy
    linarith [hit_total P h p]
  rw [e] at t
  linarith

theorem addition (a b : ℂ) :
    Complex.normSq (a+b) = Complex.normSq a + Complex.normSq b + cross a b := by
  simp [Complex.normSq_apply,cross,Complex.mul_re]
  ring

theorem count (h : balanced P) (z : reject P = 0) (g : R → Bool) :
    ∑ r, signed P g r = 8 * guess P g - 4 := by
  have e (r : R) :
      signed P g r = 2 * rightAt P g r - Complex.normSq (P.dark r) -
        (Complex.normSq (P.off r) + Complex.normSq (P.lit r)) := by
    rw [signed,rightAt,(null_iff P).mp z r,addition]
    cases g r <;> simp <;> ring
  simp only [e,sum_sub_distrib,← mul_sum,sum_add_distrib]
  unfold guess
  unfold balanced Law.mass at h
  linarith

theorem tradeoff (h : balanced P) (z : reject P = 0) (p g : R → Bool) :
    (4 * guess P g - 2)^2 + (2 * accuracy P p - 1)^2 ≤ 1 := by
  have k := signed_estimate P h p g
  rw [count P h z g] at k
  linarith

theorem quarters (h : balanced P) (z : reject P = 0) (g : R → Bool) :
    1/4 ≤ guess P g ∧ guess P g ≤ 3/4 := by
  have t := tradeoff P h z g g
  constructor <;> nlinarith [sq_nonneg (2 * accuracy P g - 1)]

theorem true_lamp (h : balanced P) (z : reject P = 0) (p g : R → Bool)
    (hp : accuracy P p = 1) : guess P g = 1/2 := by
  have t := tradeoff P h z p g
  rw [hp] at t
  nlinarith

end ClockNetwork.Resident.Ring.Cell
