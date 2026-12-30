import ModularTime.Unwrap
import Mathlib.Tactic.Positivity

/-! Observable finite search when the number of elapsed turns is
bounded. Work directly with representatives in turns. No assumption
of independence over the rationals is needed for this result. -/
namespace ModularTime.Unwrap
noncomputable section
variable {B δ p q r s u v w z x y : ℝ} {i j l m a b c d : ℤ}

def close (p : ℝ) (i : ℤ) (x B δ : ℝ) := |x| ≤ B ∧ |p + i - x| ≤ δ

def test (p q r s B δ : ℝ) := ∀ a b c d k : ℤ,
    |(a:ℝ)| ≤ 2*(B+δ) → |(b:ℝ)| ≤ 2*(B+δ) →
    |(c:ℝ)| ≤ 2*(B+δ) → |(d:ℝ)| ≤ 2*(B+δ) →
    |a*p+b*q+c*r+d*s-k| ≤ 8*B*δ+4*δ^2 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0

theorem close.sum (h : close p i x B δ) : |p+i| ≤ B+δ :=
  le_trans (le_of_eq (congrArg abs (show p+i = x+(p+i-x) by ring)))
    ((abs_add_le _ _).trans (add_le_add h.1 h.2))

theorem close.gap (h : close p i x B δ) (k : close p j y B δ) :
    |((j-i:ℤ):ℝ)| ≤ 2*(B+δ) := by
  rw [Int.cast_sub,show (j:ℝ)-i=(p+j)-(p+i) by ring,two_mul]
  exact (abs_sub _ _).trans (add_le_add k.sum h.sum)

theorem close.error (h : close p i x B δ) (k : close p i y B δ) :
    |x-y| ≤ 2*δ := by
  rw [show x-y = (p+i-y) - (p+i-x) by ring,two_mul]
  exact (abs_sub _ _).trans (add_le_add k.2 h.2)

theorem prod (h : close p i x B δ) (k : close q j y B δ) :
    |(p+i)*(q+j)-x*y| ≤ 2*B*δ + δ^2 := by
  rw [show (p+i)*(q+j)-x*y = (p+i)*(q+j-y) + (p+i-x)*y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h.sum k.2 (abs_nonneg _) ((abs_nonneg _).trans h.sum))
    (mul_le_mul h.2 k.1 (abs_nonneg _) ((abs_nonneg _).trans h.2))).trans (by linarith)

def fits (p q r s B δ : ℝ) (i j l m : ℤ) :=
  ∃ x y z w, close p i x B δ ∧ close q j y B δ ∧ close r l z B δ ∧ close s m w B δ ∧ x*w=y*z

theorem residual (h : fits p q r s B δ i j l m) :
    |(p+i)*(s+m)-(q+j)*(r+l)| ≤ 4*B*δ+2*δ^2 := by
  obtain ⟨x,y,z,w,h₁,h₂,h₃,h₄,rank⟩ := h
  have e := prod h₁ h₄
  rw [rank] at e
  rw [show (p+i)*(s+m)-(q+j)*(r+l) = ((p+i)*(s+m)-y*z)-((q+j)*(r+l)-y*z) by ring]
  exact (abs_sub _ _).trans ((add_le_add e (prod h₂ h₃)).trans (by linarith))

/-- A finite, checkable condition on the observed four phases that
forces every bounded explanation to use the same whole turns. -/
theorem unique (h : test p q r s B δ)
    (f : fits p q r s B δ i j l m) (g : fits p q r s B δ a b c d) :
    i = a ∧ j = b ∧ l = c ∧ m = d := by
  have e := (abs_sub _ _).trans (add_le_add (residual f) (residual g))
  obtain ⟨_,_,_,_,h₁,h₂,h₃,h₄,_⟩ := f
  obtain ⟨_,_,_,_,k₁,k₂,k₃,k₄,_⟩ := g
  obtain ⟨u,v,x,y⟩ := h (m-d) (c-l) (b-j) (i-a) (a*d-b*c+j*l-i*m)
    (k₄.gap h₄) (h₃.gap k₃) (h₂.gap k₂) (k₁.gap h₁) (by
      push_cast
      convert e using 1
      · congr 1
        ring
      ring)
  exact ⟨sub_eq_zero.mp y,(sub_eq_zero.mp x).symm,(sub_eq_zero.mp v).symm,sub_eq_zero.mp u⟩

end
end ModularTime.Unwrap
