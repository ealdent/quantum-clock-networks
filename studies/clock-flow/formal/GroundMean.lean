import ClockFlow.GroundEmbed

/-! Observable averages in arbitrary density matrices and a
positivity argument for quadratic operator inequalities. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
open scoped ComplexOrder
variable {J : Type*} [Fintype J] {W G : Obs J}

def avg (W A : Obs J) : ℝ := (trace (A*W)).re

theorem avg_add (W A B : Obs J) : avg W (A+B) = avg W A + avg W B := by
  simp [avg,Matrix.add_mul]

theorem avg_sub (W A B : Obs J) : avg W (A-B) = avg W A - avg W B := by
  simp [avg,Matrix.sub_mul]

theorem avg_scale (W A : Obs J) (c : ℝ) : avg W ((c:ℂ) • A) = c * avg W A := by
  simp [avg,Matrix.smul_mul]

theorem avg_square (d : density W) (A : Obs J) : 0 ≤ avg W (Aᴴ*A) := by
  have h := (d.1.mul_mul_conjTranspose_same A).trace_nonneg
  rw [trace_mul_comm,← Matrix.mul_assoc] at h
  exact (Complex.nonneg_iff.mp h).1

theorem avg_nonneg (d : density W) (g : legal G) : 0 ≤ avg W G := by
  simpa only [g.1.eq,g.2] using avg_square d G

theorem supported (g : legal G) (w : carriedBy G W) :
    G * W = W ∧ W * G = W := by
  constructor
  · calc
      _ = G * (G * W * G) := congrArg (G * ·) (Eq.symm w)
      _ = W := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,g.2]; exact w
  calc
    _ = G * W * G * G := congrArg (· * G) (Eq.symm w)
    _ = W := by rw [Matrix.mul_assoc,g.2]; exact w

variable [DecidableEq J]

theorem avg_id (d : density W) : avg W 1 = 1 := by rw [avg,Matrix.one_mul,d.2,Complex.one_re]

theorem avg_le (d : density W) (g : legal G) : avg W G ≤ 1 := by
  have k := avg_nonneg d (complement g)
  rwa [avg_sub,avg_id d,sub_nonneg] at k

omit [DecidableEq J] in
theorem avg_twice (W A : Obs J) : avg W ((2:ℂ) • A) = 2 * avg W A := by
  simpa using avg_scale W A 2

end ClockFlow.GroundRelation
