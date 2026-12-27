import Formal.ClockResidentVerdict

/-! Allow nonzero probabilities in the two guard tests. Bound a
change of the external probability of *any* winning event by the
probability of the local difference, without access to the witness. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Label
open Finset
variable {R : Type} [Fintype R]

def paid (A : R → Bool) (f : R → ℂ) :=
  ∑ r, if A r then Complex.normSq (f r) else 0

theorem event (A : R → Bool) (f g : R → ℂ) :
    (paid A f - paid A g)^2 ≤
      Law.mass (fun r => f r - g r) * Law.mass (fun r => f r + g r) := by
  let a := Law.mass (fun r => f r - g r)
  let b := Law.mass (fun r => f r + g r)
  have e (x y : ℝ) : x*y*(2*(paid A f - paid A g)) ≤ x^2*a + y^2*b := by
    simp only [paid,a,b,Law.mass,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    cases k : A r
    · simp only [Bool.false_eq_true,if_false,sub_zero,mul_zero]
      exact add_nonneg (mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
        (mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
    · have z := Trace.young (f r-g r) (f r+g r) x y
      have c : cross (f r-g r) (f r+g r) =
          2*(Complex.normSq (f r)-Complex.normSq (g r)) := by
        simp [cross,Complex.mul_re,Complex.normSq_apply]
        ring
      rw [c] at z
      exact z
  change _ ≤ a*b
  linarith only [Trace.disc a b _ e]

theorem length (f g : R → ℂ) :
    Law.mass (fun r => f r + g r) ≤ 2 * (Law.mass f + Law.mass g) := by
  simp only [Law.mass,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := Complex.normSq_nonneg (f i-g i)
  simp [Complex.normSq_apply] at h ⊢
  linarith

variable {n : ℕ} (h : 2 ≤ n) (F : State n R) (U x : ℝ)

/-- Use an upper bound U times the uniform weight for each visible
word. x² is an upper bound on the conditional probability of the
difference outcome in each tested pair. No division on empty pairs. -/
structure Tolerance : Prop where
  cap : ∀ w, Law.mass (F w) ≤ U
  small : ∀ p w, gap F w (compare h p w) ≤
    2*x^2*(Law.mass (F w) + Law.mass (F (compare h p w)))

/-- In a nonempty pair, condition on the other bits, leaving the
one compared bit unread. Its minus amplitude is the normalized
difference of the two alternatives. -/
theorem conditional (w v : Word n)
    (pos : 0 < Law.mass (F w) + Law.mass (F v)) :
    Law.mass (fun r => (q:ℂ) * (F w r - F v r)) /
        (Law.mass (F w) + Law.mass (F v)) ≤ x^2 ↔
    gap F w v ≤ 2*x^2*(Law.mass (F w) + Law.mass (F v)) := by
  have e : Law.mass (fun r => (q:ℂ) * (F w r - F v r)) = 1/2 * gap F w v := by
    simp [Law.mass,gap,mul_sum,Complex.normSq_ofReal,q_sq]
  rw [e,div_le_iff₀ pos]
  constructor <;> intro z <;> linarith

theorem nearby (k : Tolerance h F U x) (hx : 0 ≤ x)
    (A : R → Bool) (p : Fin n × Bool) (w : Word n) :
    paid A (F w) ≤ paid A (F (compare h p w)) + 4*x*U := by
  let v := compare h p w
  let m := Law.mass (F w) + Law.mass (F v)
  have hm : 0 ≤ m := add_nonneg (Law.positive_mass _) (Law.positive_mass _)
  have e : (paid A (F w) - paid A (F v))^2 ≤ (2*x*m)^2 := by
    refine (event A _ _).trans ?_
    have t := mul_le_mul (k.small p w) (length (F w) (F v)) (Law.positive_mass _)
      (show 0 ≤ 2*x^2*m by positivity)
    exact t.trans_eq (by change 2*x^2*m*(2*m) = _; ring)
  have j : paid A (F w) - paid A (F v) ≤ 2*x*m := by
    nlinarith [show 0 ≤ 2*x*m by positivity]
  have b := mul_le_mul_of_nonneg_left (add_le_add (k.cap w) (k.cap v)) hx
  change _ ≤ paid A (F v) + _
  unfold m at j
  linarith

end ClockNetwork.Resident.Ring.Label
