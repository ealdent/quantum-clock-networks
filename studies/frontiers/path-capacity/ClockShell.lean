import Frontiers.path_capacity.extensions.RemoteBorn

/-! A stationary purification in a single total-energy shell. -/
namespace RemoteTime
open PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]

variable (C : Clock d)

/-- One auxiliary vector per occupied energy, with opposite energy. -/
def ket (z : Fin d × C.active) := C.columns z.1 z.2
def pair := vecMulVec (ket C) (star (ket C))

theorem pair_entry (i j a b) :
    pair C (i,a) (j,b) = C.columns i a * star (C.columns j b) := rfl

theorem unit : (pair C).trace = 1 := by
  have t : (pair C).trace = (C.columnsᴴ * C.columns).trace := by
    simp only [trace,diag_apply,Fintype.sum_prod_type,pair_entry,Matrix.mul_apply,
      conjTranspose_apply]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  rw [t,C.bands,Matrix.trace_diagonal,← Complex.ofReal_sum,C.mass_sum,Complex.ofReal_one]

def source : Joint C C.active where
  energy a := -a.val
  state := pair C
  pos := posSemidef_vecMulVec_self_star _
  tr := unit C
  steady i j a b ne := by
    rw [pair_entry]
    by_cases h : C.energy i = a.val
    · have u : C.energy j ≠ b.val := fun k => ne (by rw [h,k];ring)
      simp [Clock.columns,u]
    simp [Clock.columns,h]

theorem formula (i j) (F : CMat C.active) (hi : 0 < C.p i) (hj : 0 < C.p j) :
    read (pair C) F i j =
      ((√(C.p i):ℂ) * (√(C.p j):ℂ)) * F ⟨C.energy j,C.occupied hj⟩ ⟨C.energy i,C.occupied hi⟩ := by
  let a : C.active := ⟨C.energy i,C.occupied hi⟩
  let b : C.active := ⟨C.energy j,C.occupied hj⟩
  rw [read,Matrix.of_apply,sum_eq_single_of_mem a (mem_univ _)]
  · rw [sum_eq_single_of_mem b (mem_univ _)]
    · simp [pair_entry,Clock.columns,a,b]
    intro v _ ne
    have z : C.energy j ≠ v.val := fun t => ne (Subtype.ext t.symm)
    simp [pair_entry,Clock.columns,z]
  intro u _ ne
  have z : C.energy i ≠ u.val := fun t => ne (Subtype.ext t.symm)
  simp [pair_entry,Clock.columns,z]

end
end RemoteTime
