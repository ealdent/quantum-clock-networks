import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace JTReadout

/-- The two candidates differ by c/4 times Z on the marker,
    tensored with the identity on the old record. The difference of
    accept probabilities has no off-diagonal contribution. -/
def score (c a b d e : ℝ) := 1/2 + c*(a+b-d-e)/8

theorem paired (p q c a b d e : ℝ)
    (separation : p-q = c*(a+b-d-e)/4) :
    (p+(1-q))/2 = score c a b d e := by
  unfold score
  linarith

/-- No response when the display belongs to the old memory only,
    even with a different rotated memory basis. -/
theorem untouched (c u v : ℝ) : score c u v u v = 1/2 := by
  unfold score
  ring

/-- A worst-case bound r on each disagreement with the unperturbed
    display limits the improvement. This includes unsharp effects. -/
theorem stability (c r a b d e : ℝ) (hc : 0 ≤ c)
    (a1 : a ≤ 1) (a0 : 1-r ≤ a) (b1 : b ≤ r) (b0 : 0 ≤ b)
    (d1 : d ≤ 1) (d0 : 1-r ≤ d) (e1 : e ≤ r) (e0 : 0 ≤ e) :
    |score c a b d e - 1/2| ≤ c*r/4 := by
  have hi := mul_le_mul_of_nonneg_left (show a+b-d-e ≤ 2*r by linarith) hc
  have lo := mul_le_mul_of_nonneg_left (show -(2*r) ≤ a+b-d-e by linarith) hc
  unfold score
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem full_requires_replacement (c r : ℝ) (hc : 0 < c)
    (bound : c/4 ≤ c*r/4) : 1 ≤ r := by
  apply le_of_mul_le_mul_left _ hc
  linarith

/-- The only nontrivial fixed-number sector is the span 01,10.
    u,v give the real rotation of this pair. -/
theorem preserves (u v x y : ℝ) (h : u^2+v^2=1) :
    (u*x+v*y)^2+(u*y-v*x)^2 = x^2+y^2 := by
  nlinarith only [congrArg (fun t => t*(x^2+y^2)) h]

theorem sharp (c t : ℝ) :
    score c 1 t (1-t) 0 = 1/2+c*t/4 := by unfold score; ring

theorem back_to_chance (c t : ℝ) (hc : 0 < c)
    (h : score c 1 t (1-t) 0 = 1/2) : t = 0 := by
  rw [sharp] at h
  exact (mul_eq_zero.mp (show c*t=0 by linarith)).resolve_left hc.ne'

theorem diagonal_phase (c p q : ℝ) :
    score c p (1-p) q (1-q) = 1/2 := by unfold score; ring

/-- In the degenerate sector a basis-independent assignment has to
    commute with the sign change diag(1,-1) and the interchange.
    These three entry relations force it to be scalar. -/
theorem no_choice (a b c d : ℝ) (s : b = -b) (t : -c = c) (p : a = d) :
    b=0 ∧ c=0 ∧ a=d := by
  exact ⟨by linarith,by linarith,p⟩

theorem sample (r : ℝ) (hr : r ≤ 1/10) :
    score (3/5) 1 r (1-r) 0 ≤ 103/200 := by
  rw [sharp]
  linarith

#print axioms paired
#print axioms untouched
#print axioms stability
#print axioms full_requires_replacement
#print axioms preserves
#print axioms sharp
#print axioms back_to_chance
#print axioms diagonal_phase
#print axioms no_choice
#print axioms sample
end JTReadout
