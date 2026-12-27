import Frontiers.path_capacity.extensions.RemotePositive
import Frontiers.path_capacity.extensions.RemoteOptimum

/-! The columns of the purification are orthogonal and nonzero. The complementary read map is an order embedding up to transpose. -/
namespace RemoteTime
open PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]

variable (C : Clock d)

theorem sandwich (F : CMat C.active) :
    read (pair C) F = C.columns * Fᵀ * C.columnsᴴ := by
  ext i j
  simp only [read,Matrix.of_apply,pair_entry,Matrix.mul_apply,transpose_apply,
    conjTranspose_apply,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def marginalState := C.columns * C.columnsᴴ

theorem fixed : read (pair C) 1 = marginalState C := by
  rw [sandwich,Matrix.transpose_one,Matrix.mul_one,marginalState]

def inverse := (diagonal fun a => (C.mass a : ℂ)⁻¹) * C.columnsᴴ

theorem left : inverse C * C.columns = 1 := by
  rw [inverse,Matrix.mul_assoc,C.bands,diagonal_mul_diagonal]
  have q (a) := Complex.ofReal_ne_zero.mpr (C.mass_pos a).ne'
  simp [q]

theorem recover (F : CMat C.active) :
    inverse C * read (pair C) F * (inverse C)ᴴ = Fᵀ := by
  rw [sandwich,← Matrix.mul_assoc,← Matrix.mul_assoc,left,Matrix.one_mul,
    Matrix.mul_assoc,← Matrix.conjTranspose_mul,left,conjTranspose_one,Matrix.mul_one]

theorem reflects (F : CMat C.active) :
    (read (pair C) F).PosSemidef ↔ F.PosSemidef := by
  constructor
  · intro h
    have m := h.mul_mul_conjTranspose_same (inverse C)
    rw [recover] at m
    simpa using m.transpose
  exact positive_read _ (source C).pos

theorem faithful {F G : CMat C.active} (e : read (pair C) F = read (pair C) G) :
    F = G := by
  have t := congrArg (fun V => inverse C * V * (inverse C)ᴴ) e
  simp only [recover] at t
  exact Matrix.transpose_injective t

end
end RemoteTime
