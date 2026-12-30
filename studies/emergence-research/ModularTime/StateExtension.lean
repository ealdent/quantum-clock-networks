import ModularTime.Calibrate

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Space (I : Type*) := (I → ℝ) × ℝ

def dot (u v : Space I) := (∑ i, u.1 i * v.1 i) + u.2 * v.2
def subtract (d : I → ℝ) (z : ℝ) (u : Space I) (i : I) :=
  u.1 i - z * u.2 * d i

def whole (x d : I → ℝ) (z : ℝ) (u : Space I) : Space I :=
  (fun i => x i * subtract d z u i, -z * ∑ i, d i * x i * subtract d z u i)

def state (d : I → ℝ) (P R : ℝ) : Space I := (fun i => P*d i,R)

variable {x d : I → ℝ} {P R z : ℝ}

omit [DecidableEq I] in
theorem bilinear (u v : Space I) (x d : I → ℝ) (z : ℝ) :
    dot u (whole x d z v) = ∑ i, x i * subtract d z u i * subtract d z v i := by
  simp only [dot,whole,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [subtract]
  ring

omit [DecidableEq I] in
theorem symmetric (x d : I → ℝ) (z : ℝ) (u v : Space I) :
    dot u (whole x d z v) = dot v (whole x d z u) := by
  rw [bilinear,bilinear]
  apply sum_congr rfl
  intro i _
  ring

omit [DecidableEq I] in
theorem nonnegative (l : ∀ i, 0 < x i) (d : I → ℝ) (z : ℝ) (u : Space I) :
    0 ≤ dot u (whole x d z u) := by
  rw [bilinear]
  apply sum_nonneg
  intro i _
  rw [mul_assoc,← sq]
  exact mul_nonneg (l i).le (sq_nonneg _)

omit [DecidableEq I] in
theorem kernel (l : ∀ i, 0 < x i) (r : R ≠ 0) (u : Space I) :
    whole x d (P/R) u = 0 ↔ ∃ b : ℝ, u = b • state d P R := by
  constructor
  · intro h
    refine ⟨u.2/R,?_⟩
    have a (i : I) := congrArg (fun v : Space I => v.1 i) h
    apply Prod.ext
    · funext i
      have k : subtract d (P/R) u i = 0 :=
        (mul_eq_zero.mp (show x i * subtract d (P/R) u i = 0 from a i)).resolve_left (l i).ne'
      change u.1 i = u.2/R * (P*d i)
      rw [sub_eq_zero.mp k]
      ring
    exact (div_mul_cancel₀ _ r).symm
  rintro ⟨b,rfl⟩
  have g (i : I) : subtract d (P/R) (b • state d P R) i = 0 := by
    change b*(P*d i) - P/R*(b*R)*d i = 0
    field_simp
    ring
  simp [whole,g]
  rfl

omit [DecidableEq I] in
theorem compressed (x d : I → ℝ) (z : ℝ) (u : I → ℝ) :
    (whole x d z (u,0)).1 = fun i => x i * u i := by
  simp [whole,subtract]

def operator (x d : I → ℝ) (z : ℝ) : Space I →ₗ[ℝ] Space I where
  toFun := whole x d z
  map_add' u v := by
    apply Prod.ext
    · funext i
      simp [whole,subtract]
      ring
    simp [whole,subtract,mul_sum]
    rw [← neg_add,neg_inj,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  map_smul' r u := by
    apply Prod.ext
    · funext i
      simp [whole,subtract]
      ring
    simp [whole,subtract,mul_sum]
    apply sum_congr rfl
    intro i _
    ring

end ModularTime.Krylov
end
