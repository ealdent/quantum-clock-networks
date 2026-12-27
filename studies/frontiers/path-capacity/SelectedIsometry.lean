import Frontiers.path_capacity.extensions.ExactSelection

/-! Collapse the two occupied energy subspaces to their normalized occupied vectors. This gives a genuine isometry even when the physical spectrum has spectator levels. -/
namespace ChosenDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead DateBit

variable {C : Clock d} {L x : ℝ}

theorem label (h : 0 < x) (s : spectrum C L x) :
    ∃ e : Fin 2 ≃ C.active, (e 1).val - (e 0).val = 2*x ∧
      C.mass (e 0) * C.mass (e 1) = (L/(2*x))^2 := by
  obtain ⟨a,b,k,y,_,z⟩ := s
  have n : a ≠ b := by intro t;rw [t] at y;linarith
  let f : Fin 2 → C.active := ![b,a]
  have u : Function.Bijective f := by
    constructor
    · intro i j m
      fin_cases i <;> fin_cases j <;> first | rfl | exact (n m).elim | exact (n m.symm).elim
    intro t
    have w := mem_univ t
    rw [k,mem_insert,mem_singleton] at w
    rcases w with rfl|rfl
    · exact ⟨1,rfl⟩
    exact ⟨0,rfl⟩
  exact ⟨Equiv.ofBijective f u,y,(mul_comm _ _).trans z⟩

theorem budget [NeZero d] (l : 0 ≤ L) (h : 0 < x) (s : spectrum C L x) :
    C.source.budget L := by
  obtain ⟨a,b,k,y,_,z⟩ := s
  have n : a ≠ b := by intro t;rw [t] at y;linarith
  have u := (C.two_sums k n).2.1
  rw [y,z,div_pow,div_mul_cancel₀ _ (by positivity)] at u
  exact (C.length_iff L).mpr (le_of_sq_le_sq u.le l)

namespace Doublet
variable (C : Clock d) (e : Fin 2 ≃ C.active)

def small : Clock 2 where
  energy i := (e i).val
  p i := C.mass (e i)
  pos i := (C.mass_pos (e i)).le
  total := (Equiv.sum_comp e C.mass).trans C.mass_sum

def columns := C.columns.submatrix id e
def amp (j : Fin 2) : ℂ := ↑(√(C.mass (e j)))
def embed := columns C e * Matrix.diagonal fun j => (amp C e j)⁻¹

theorem nonzero (i : Fin 2) : amp C e i ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (C.mass_pos _)).ne'

theorem orthogonal : (columns C e)ᴴ * columns C e =
    Matrix.diagonal fun i => (amp C e i)^2 := by
  rw [columns,conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    C.bands]
  ext i j
  by_cases m : i = j
  · subst j
    simp only [submatrix_apply,diagonal_apply_eq,amp,← Complex.ofReal_pow,
      Real.sq_sqrt (C.mass_pos _).le]
  rw [submatrix_apply,diagonal_apply_ne _ (e.injective.ne m),diagonal_apply_ne _ m]

theorem iso : (embed C e)ᴴ * embed C e = 1 := by
  have t (i) : star ((amp C e i)⁻¹) = (amp C e i)⁻¹ := by simp [amp]
  rw [embed,conjTranspose_mul,diagonal_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc
    (columns C e)ᴴ,orthogonal,diagonal_mul_diagonal,diagonal_mul_diagonal]
  have m (i) : star ((amp C e i)⁻¹) * (amp C e i ^ 2 * (amp C e i)⁻¹) = 1 := by
    rw [t]
    have h := nonzero C e i
    field_simp
  simp only [Pi.star_apply,m]
  simp
end Doublet

end
end ChosenDate
