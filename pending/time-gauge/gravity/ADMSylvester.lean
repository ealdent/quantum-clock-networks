import ADMConfigurations
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Pointwise positive definiteness on configuration space

The three-dimensional Sylvester criterion follows by completing squares
without dividing by any minor. The converse tests two nonzero vectors
and uses positivity of the determinant of a positive definite matrix.
-/
noncomputable section
namespace ADM.Quantum
open TorusSpace
open scoped Matrix
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000

private theorem det_matrix (A : Matrix I I ℝ) : det A = A.det := by
  rw [Matrix.det_fin_three]
  unfold det
  ring

private theorem complete_squares (A : Matrix I I ℝ) (s : Sym A) (u : I → ℝ) :
    (A 0 0 * minor₂ A) * (star u ⬝ᵥ (A *ᵥ u)) =
    minor₂ A * (A 0 0 * u 0 + A 0 1 * u 1 + A 0 2 * u 2)^2 +
    (minor₂ A * u 1 + (A 0 0 * A 1 2 - A 0 1 * A 0 2) * u 2)^2 +
    A 0 0 * det A * (u 2)^2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, det, minor₂, s 1 0, s 2 0, s 2 1]
  ring

private theorem squares_positive (a b c d e f : ℝ) (ha : 0 < a) (hd : 0 < d) (hf : 0 < f)
    (u : I → ℝ) (hu : u ≠ 0) :
    0 < d * (a * u 0 + b * u 1 + c * u 2)^2 + (d * u 1 + e * u 2)^2 + a * f * (u 2)^2 := by
  by_cases z : u 2 = 0
  · by_cases y : u 1 = 0
    · have x : u 0 ≠ 0 := fun h => hu (by funext i; fin_cases i; exact h; exact y; exact z)
      simp only [z, y, mul_zero, add_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact mul_pos hd (sq_pos_of_ne_zero (mul_ne_zero ha.ne' x))
    · simp only [z, mul_zero, add_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hd.le (sq_nonneg _))
        (sq_pos_of_ne_zero (mul_ne_zero hd.ne' y))
  · exact add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg hd.le (sq_nonneg _)) (sq_nonneg _))
      (mul_pos (mul_pos ha hf) (sq_pos_of_ne_zero z))

theorem sylvester_three (A : Matrix I I ℝ) :
    (Sym A ∧ 0 < A 0 0 ∧ 0 < minor₂ A ∧ 0 < det A) ↔ A.PosDef := by
  constructor
  · rintro ⟨s,a,d,f⟩
    refine ⟨Matrix.IsHermitian.ext (fun i j => by simpa using s j i),?_⟩
    intro u hu
    apply pos_of_mul_pos_right _ (mul_pos a d).le
    rw [complete_squares A s u]
    exact squares_positive _ _ _ _ _ _ a d f u hu
  · intro h
    have s : Sym A := fun i j => by simpa using h.isHermitian.apply j i
    have a : 0 < A 0 0 := by
      have nz : (![1,0,0] : I → ℝ) ≠ 0 := by
        intro e
        have r := congrFun e 0
        norm_num at r
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h.2 _ nz
    have d : 0 < minor₂ A := by
      let u : I → ℝ := ![-A 0 1,A 0 0,0]
      have nz : u ≠ 0 := fun e => a.ne' (congrFun e 1)
      have e : star u ⬝ᵥ (A *ᵥ u) = A 0 0 * minor₂ A := by
        simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_three, minor₂]
        ring
      exact pos_of_mul_pos_right (e ▸ h.2 u nz) a.le
    exact ⟨s,a,d,by rw [det_matrix]; exact h.det_pos⟩

def atPoint (q : Tensor R) (x : Point) : Matrix I I ℝ :=
  Matrix.of (fun i j => eval x (q i j))

theorem admissible_iff (q : Tensor R) : Admissible q ↔ ∀ x, (atPoint q x).PosDef := by
  have e (x : Point) : (atPoint q x).PosDef ↔
      (Sym (atPoint q x) ∧ 0 < eval x (q 0 0) ∧
        0 < eval x (minor₂ q) ∧ 0 < eval x (det q)) := by
    rw [← sylvester_three]
    simp only [atPoint, minor₂, det, Matrix.of_apply, map_mul, map_sub, map_add]
  constructor
  · rintro ⟨s,a,d,f⟩ x
    exact (e x).mpr ⟨fun i j => congrArg (eval x) (s i j),a x,d x,f x⟩
  · intro h
    have H x := (e x).mp (h x)
    exact ⟨fun i j => eval_ext fun x => (H x).1 i j,
      fun x => (H x).2.1, fun x => (H x).2.2.1, fun x => (H x).2.2.2⟩

theorem carrier_iff (q : Tensor R) (f : R) :
    pack (q,f) ∈ region.carrier ↔ ∀ x, (atPoint q x).PosDef := admissible_iff q

theorem positive_definite (z : Q) (x : Point) : (atPoint (g z).q x).PosDef :=
  (admissible_iff _).mp (admissible z) x

#print axioms sylvester_three
#print axioms admissible_iff
#print axioms carrier_iff
#print axioms positive_definite
end ADM.Quantum
