import Formal.ClockResidentVariation

/-! Total sign, with an arbitrary finite register left unread.
A predictor of the current mask may use this register as well as
all the hidden data. It does not get the marks or flags. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Panel
open Finset Axes
variable {n : ℕ} [NeZero n] {R : Type} [Fintype R]
variable (F : R → V n)

def signs := ∑ r, score (F r)
def deficit := ∑ r, ∑ u, loss (slice (F r) u)
def exactMask (b : R → Data n → Legal n) :=
  ∑ r, ∑ u, Complex.normSq (slice (F r) u (b r u))

omit [NeZero n] in
theorem reading :
    (∑ r, ∑ z : Point n, signedCount z.1 * Complex.normSq (read (F r) z)) = signs F :=
  sum_congr rfl fun _ _ => simultaneous _

omit [NeZero n] in
theorem frequencies :
    signs F = 2 * (∑ i, Parity.plus (fixed i) F) - n * Parity.mass F := by
  rw [signs]
  simp only [score]
  rw [sum_comm]
  have e := sum_congr (s₁ := univ) (s₂ := univ) rfl
    (fun i (_ : i ∈ univ) => (Parity.mean (fixed i) F).symm)
  simpa [sum_sub_distrib,← mul_sum] using e

theorem nonnegative : 0 ≤ deficit F :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _

variable (h : 2 ≤ n) (hf : ∀ r, Supported plain (F r))
include h hf

theorem account :
    signs F = q * (2 * Parity.mass F - deficit F) := by
  simp only [signs,fun r => identity h (F r) (hf r),deficit,Parity.mass,
    ← mul_sum,sum_sub_distrib]

theorem ceiling : signs F ≤ 2*q*Parity.mass F := by
  rw [account F h hf]
  linarith [mul_nonneg q_pos.le (nonnegative F)]

theorem costs (b : R → Data n → Legal n) (x y : ℝ) :
    4*x*y*(exactMask F b - Parity.mass F / (2*n)) ≤
      x^2 * deficit F + y^2 * (4*Parity.mass F - deficit F) := by
  simp only [exactMask,Parity.mass,fun r => total_mass _ (hf r),deficit,
    mul_sum,div_eq_mul_inv,sum_mul,← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun r _ => sum_le_sum fun u _ => ?_
  simpa only [div_eq_mul_inv] using advantage (slice (F r) u) h (b r u) x y

theorem mask_bound (b : R → Data n → Legal n) :
    4 * (exactMask F b - Parity.mass F / (2*n))^2 ≤
      deficit F * (4*Parity.mass F - deficit F) := by
  have k := Trace.disc (deficit F) (4*Parity.mass F - deficit F)
    (4*(exactMask F b - Parity.mass F / (2*n))) (fun r s => by
      rw [show r*s*(4*(exactMask F b - Parity.mass F / (2*n))) =
        4*r*s*(exactMask F b - Parity.mass F / (2*n)) by ring]
      exact costs F h hf b r s)
  linarith only [k]

theorem maximum (top : signs F = 2*q*Parity.mass F) (r : R) (u : Data n)
    (a b : Legal n) : slice (F r) u a = slice (F r) u b := by
  have z : deficit F = 0 := by
    apply (mul_eq_zero.mp (show q * deficit F = 0 from by linarith [account F h hf])).resolve_left
    exact q_pos.ne'
  have pos (r : R) (u : Data n) : 0 ≤ loss (slice (F r) u) :=
    sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have v := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => pos i j)).mp
    z r (mem_univ r)
  have w := (sum_eq_zero_iff_of_nonneg (fun j _ => pos r j)).mp v u (mem_univ u)
  apply constant h
  intro i
  have zero := (sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp w i (mem_univ i)
  exact (sub_eq_zero.mp (Complex.normSq_eq_zero.mp zero)).symm

end ClockNetwork.Resident.Ring.Panel
