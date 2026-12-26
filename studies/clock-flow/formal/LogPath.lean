import ClockFlow.Survival
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Dimension-free commutator estimate for a logarithm with a cutoff.
Instead of polynomial approximation, differentiate the path of conjugations. -/
noncomputable section
namespace ClockFlow.Cutoff
open Set
variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] {Z X Y A B F G D : R} {t r s : ℝ}

def gap (A X : R) := ‖A*X-X*A‖

omit [NormedAlgebra ℂ R] in
theorem symmetry (A X : R) : gap A X = gap X A := norm_sub_rev _ _

omit [NormedAlgebra ℂ R] in
theorem sandwiched (a : ‖A‖ ≤ 1) (b : ‖B‖ ≤ 1) (X : R) : ‖A*X*B‖ ≤ ‖X‖ :=
  (norm_mul_le _ _).trans <| (mul_le_of_le_one_right (norm_nonneg _) b).trans <|
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) a)

structure Inverse (Z : R) (t : ℝ) (D : R) : Prop where
  norm : ‖D‖ ≤ 1
  left : D*(1+t • Z) = 1
  right : (1+t • Z)*D = 1

theorem Inverse.move (p : Inverse Z t D) (X : R) :
    D*Z*X-X*(Z*D) = D*(Z*X-X*Z)*D := by
  have a : D*Z*X = D*Z*X*((1+t • Z)*D) := by rw [p.right,mul_one]
  have b : X*(Z*D)=D*(1+t • Z)*X*(Z*D) := by rw [p.left,one_mul]
  rw [a,b]
  simp only [add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,mul_sub,sub_mul,
    mul_assoc]
  abel

theorem Inverse.bound (p : Inverse Z 1 D) (X : R) :
    gap D X ≤ gap Z X := by
  have a := p.left
  have b := p.right
  rw [one_smul,mul_add,mul_one,add_comm,← eq_sub_iff_add_eq] at a
  rw [one_smul,add_mul,one_mul,add_comm,← eq_sub_iff_add_eq] at b
  have k := p.move X
  rw [a,b] at k
  have g := sandwiched p.norm p.norm (Z*X-X*Z)
  rw [← k,sub_mul,mul_sub,one_mul,mul_one,show X-D*X-(X-X*D)=X*D-D*X by abel,
    norm_sub_rev] at g
  exact g

structure Curve (Z F : R) (s : ℝ) where
  f : ℝ → R
  g : ℝ → R
  d : ℝ → R
  c : ℂ
  size : ‖c‖ = s
  start : ∀ X, f 0*X*g 0 = X
  finish : f 1 = F
  inverse : g 1*f 1 = 1
  small : ∀ t ∈ Icc (0:ℝ) 1, ‖f t‖ ≤ 1 ∧ ‖g t‖ ≤ 1
  kernel : ∀ t ∈ Icc (0:ℝ) 1, Inverse Z t (d t)
  df : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (c • (f t*(d t*Z))) t
  dg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (-c • ((Z*d t)*g t)) t

end ClockFlow.Cutoff
