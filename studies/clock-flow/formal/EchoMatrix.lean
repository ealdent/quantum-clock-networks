import ClockFlow.SecondClock

/-! A recurrent completion with the same affine group on the first clock.
The column identities specify equality of the acting matrices. -/
noncomputable section
namespace ClockFlow.Return
open Real
variable {a b c d p x h : ℝ}

def upper (a : ℝ) (w : ℝ × ℝ) := (w.1+a*w.2,w.2)
def lower (c b : ℝ) (w : ℝ × ℝ) := (w.1,w.2+c*b*w.1)
def diag (k : ℝ) (w : ℝ × ℝ) := (k*w.1,w.2/k)

theorem gauss (a b : ℝ) (c : ℝ) (w : ℝ × ℝ) :
    let r := c*a*b
    let k := 1+r+r^2
    upper (-a) (lower c (-b) (upper a (lower c b w))) =
      lower c (-(b*r/k)) (diag k (upper (a*r/k) w)) := by
  intro r k
  have pk : 0 < k := by unfold k; nlinarith [sq_nonneg (r+1/2)]
  ext <;> simp only [upper,lower,diag] <;> field_simp <;> unfold k r <;> ring

theorem positive (h : 0 ≤ x) : 1 ≤ 1+x+x^2 := by nlinarith

theorem cube (e t : ℝ) (he : e ≠ 0) :
    e^3*(t/e)*(t/e) = e*t^2 ∧ (t/e)*(e*t^2) = t^3 := by
  constructor <;> field_simp

theorem fourth (e t : ℝ) (he : e ≠ 0) :
    e^4*(t/e)*(t/e) = e^2*t^2 ∧ (t/e)*(e^2*t^2) = e*t^3 := by
  constructor <;> field_simp

/-- Radial Laplacian on p^(-h) f(p), after cancellation of p^(-h).
u, v and w are the first three Taylor data of f at p. -/
theorem radial (hp : 0 < p) (h u v w : ℝ) :
    -(p*(w-2*h/p*v+h*(h+1)/p^2*u)+2*h*(v-h/p*u)) =
      -p*w+h*(h-1)/p*u := by field_simp; ring

/-- PQ + QP on a jet of f for Q = d/p - cp ∂². -/
theorem casimir (hp : 0 < p) (c d u v w : ℝ) :
    p*(d/p*u-c*p*w)+(d/p*(p*u)-c*p*(p*w+2*v)) =
      2*c*(-p^2*w-p*v)+2*d*u := by field_simp; ring

theorem mode_cost (hp : 0 < p) (hd : 0 < d) (x : ℝ) :
    2*√(d+x^2) ≤ p + (d+x^2)/p := by
  have m := sq_sqrt (show 0 ≤ d+x^2 by positivity)
  rw [add_comm p,← sub_le_iff_le_add,le_div_iff₀ hp]
  nlinarith only [m,sq_nonneg (p-√(d+x^2))]

theorem bottom (hd : 0 < d) (x : ℝ) :
    let r := √(d+x^2)
    r + (d+x^2)/r = 2*r := by
  intro r
  have g : 0 < r := by unfold r; positivity
  have b : r^2=d+x^2 := sq_sqrt (by positivity)
  field_simp
  linarith

end ClockFlow.Return
