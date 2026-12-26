import ClockFlow.Crest

/-! Remove the three low harmonics using the three pinned phases.
D measures the largest chord after the reference translation. -/
noncomputable section
namespace ClockFlow.Calibration
open Golden MeasureTheory
variable {D ε W x y u v a b r : ℝ}

def low (A B C x y : ℝ) := A+B*x+C*y

structure Pins (A B C D ε : ℝ) where
  R : ℝ → ℝ
  initial : D ≤ 1/1000000
  nonneg : 0 ≤ D
  budget : Crest R (10*ε+D^2)
  left : ∃ t, A-B+R t = 0
  right : ∃ t, A+B+R t = 0
  third : ∃ t x y, |x| ≤ 1 ∧ 1/2 ≤ |y| ∧ low A B C x y+R t = 0
  worst : ∃ t x y, |x| ≤ 1 ∧ |y| ≤ 1 ∧ D ≤ 2*|low A B C x y+R t|

variable {A B C : ℝ}

theorem low_bound {q : ℝ} (h : |A|+|B| ≤ q) (u : |x| ≤ 1) :
    |A+B*x| ≤ q :=
  (abs_add_le _ _).trans ((add_le_add le_rfl (by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg B) u : |B*x| ≤ |B|)).trans h)

namespace Pins
variable (p : Pins A B C D ε)
include p

theorem reduce : D^3 ≤ 221184*(10*ε+D^2)^2 := by
  obtain ⟨z,x,y,b,c,l⟩ := p.third
  obtain ⟨s,e⟩ := p.left
  obtain ⟨t,f⟩ := p.right
  obtain ⟨m,u,v,j,k,w⟩ := p.worst
  let q := max (max |p.R z| |p.R s|) (max |p.R t| |p.R m|)
  have qr : ∃ a, q = |p.R a| := by
    unfold q
    rcases max_choice (max |p.R z| |p.R s|) (max |p.R t| |p.R m|) with h|h <;> rw [h]
    · rcases max_choice |p.R z| |p.R s| with r|r
      · exact ⟨z,r⟩
      · exact ⟨s,r⟩
    · rcases max_choice |p.R t| |p.R m| with r|r
      · exact ⟨t,r⟩
      · exact ⟨m,r⟩
  have h1 : |p.R z| ≤ q := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : |p.R s| ≤ q := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : |p.R t| ≤ q := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : |p.R m| ≤ q := (le_max_right _ _).trans (le_max_right _ _)
  have r : |A|+|B| ≤ q := by
    rw [abs_le] at h2 h3
    rcases le_total 0 A with e1|e1 <;> rcases le_total 0 B with e2|e2 <;>
      first | rw [abs_of_nonneg e1,abs_of_nonneg e2]; linarith
            | rw [abs_of_nonneg e1,abs_of_nonpos e2]; linarith
            | rw [abs_of_nonpos e1,abs_of_nonneg e2]; linarith
            | rw [abs_of_nonpos e1,abs_of_nonpos e2]; linarith
  have f1 : |C| ≤ 4*q := by
    have h : |C*y| ≤ 2*q := by
      unfold low at l
      rw [abs_le] at h1 ⊢
      have a := abs_le.mp (low_bound r b)
      constructor <;> linarith
    rw [abs_mul] at h
    linarith [mul_le_mul_of_nonneg_left c (abs_nonneg C)]
  have z1 : |C*v| ≤ 4*q := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) k).trans f1
  have z2 : D ≤ 12*q := by
    unfold low at w
    linarith only [w,abs_add_le (A+B*u+C*v) (p.R m),abs_add_le (A+B*u) (C*v),
      low_bound r j,h4,z1]
  obtain ⟨a,ha⟩ := qr
  rw [ha] at z2
  linarith only [pow_le_pow_left₀ p.nonneg z2 3,p.budget.height a]

theorem chord : D^3 ≤ 100000000*ε^2 := by
  have v := p.initial
  have w := p.nonneg
  linarith only [p.reduce,sq_nonneg (10*ε-D^2),
    mul_le_mul_of_nonneg_right v (pow_nonneg w 3),pow_nonneg w 3]

theorem square (h : 0 ≤ ε) : D^2 ≤ 10*ε := by
  have k : D^3*D ≤ (100000000*ε^2)*(1/1000000) :=
    mul_le_mul p.chord p.initial p.nonneg (by positivity)
  nlinarith [sq_nonneg (D^2)]

end Pins
end ClockFlow.Calibration
