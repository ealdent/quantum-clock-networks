import ClockFlow.EntropyPlane

/-! One excitation, three reference entropies, and the entropy in
an unknown wedge and its modular dilation. No displacement or energy
as an input to the readout. -/
noncomputable section
namespace ClockFlow.Wedge
variable {u v x y r : ℝ}

open Real

structure Views where
  base : ℝ
  left : ℝ
  right : ℝ
  first : ℝ
  second : ℝ

def views (S : ℝ → ℝ → ℝ) (u v : ℝ) : Views :=
  ⟨S 0 0,S 1 0,S 0 1,S u v,S (2*u) (v/2)⟩

namespace Views
variable (d : Views)

def F := d.base + d.first - 2*d.second
def G := 2*d.base - 4*d.first + 2*d.second
def A := 3*(d.base-d.left)
def B := 3*(d.base-d.right)
def plus := d.F/d.A
def minus := d.G/d.B
def clock := √(-d.plus*d.minus)

structure Fits (u v : ℝ) : Prop where
  a : 0 < d.A
  b : 0 < d.B
  f : d.F = u*d.A
  g : d.G = v*d.B

variable {d}

theorem Fits.read (p : d.Fits u v) : d.plus = u ∧ d.minus = v := by
  rw [plus,minus,p.f,p.g,mul_div_cancel_right₀ _ p.a.ne',mul_div_cancel_right₀ _ p.b.ne']
  exact ⟨rfl,rfl⟩

theorem Fits.future (p : d.Fits u v) : 0 ≤ d.F ∧ d.G ≤ 0 ↔ 0 ≤ u ∧ v ≤ 0 := by
  rw [p.f,p.g,mul_nonneg_iff_of_pos_right p.a]
  have k : v*d.B ≤ 0*d.B ↔ v ≤ 0 := mul_le_mul_iff_of_pos_right p.b
  rw [zero_mul] at k
  rw [k]

theorem Fits.proper (p : d.Fits (x+y) (y-x)) : d.clock = duration (x+y) (x-y) := by
  rw [clock,p.read.1,p.read.2,duration]
  congr 1
  ring

theorem one_loss (A B : ℝ) (h : 0 < A) (k : 0 < B) :
    ∃ u v, 0 < u ∧ v < 0 ∧ u*A+v*B = 0 := by
  exact ⟨B,-A,k,neg_neg_of_pos h,by ring⟩

end Views

theorem two_views {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {f : E →L[ℝ] ℝ} {a b : E} (k : E)
    (d : HasFDerivAt F f 0) (A : 0 < f a) (B : f b < 0) (u v : ℝ) :
    (views (weight F a b k) u v).Fits u v := by
  constructor <;> simp only [Views.F,Views.G,Views.A,Views.B,views,affine d]
  · nlinarith [mul_pos pi_pos A]
  · nlinarith [mul_neg_of_pos_of_neg pi_pos B]
  · ring
  · ring

end ClockFlow.Wedge
