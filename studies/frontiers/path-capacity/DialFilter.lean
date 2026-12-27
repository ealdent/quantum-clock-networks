import Frontiers.path_capacity.extensions.BestFraction

/-! Label the three occupied energies and change the reference phase to the midpoint of the time window. -/
namespace RemoteTime
open PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]

namespace Example
open PathClock.Dial

def label (i : Fin 3) : clock.active :=
  ⟨clock.energy i,clock.occupied (by fin_cases i <;> norm_num [clock])⟩

theorem bijective : Function.Bijective label := by
  constructor
  · intro i j h
    have e : clock.energy i = clock.energy j := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [clock] at e
  intro a
  obtain ⟨i,h,_⟩ := clock.represents a
  exact ⟨i,Subtype.ext h⟩

def U : SignalRead.Frame (Fin 3) := ⟨clock.propagator (1/2),clock.unitary _⟩

def raw := (screen clock law Set.univ).submatrix label label
def centered := U.val * raw * U.valᴴ

theorem index_iff (M : CMat clock.active) :
    M.PosSemidef ↔ (M.submatrix label label).PosSemidef := by
  refine ⟨fun h => h.submatrix label,fun p => ?_⟩
  obtain ⟨g,hg⟩ := Function.surjective_iff_hasRightInverse.mp bijective.2
  have e : label ∘ g = id := funext hg
  have t := p.submatrix g
  rwa [submatrix_submatrix,e,Matrix.submatrix_id_id] at t

theorem test (q : ℝ) : fits clock law q ↔ (1 - q • centered).PosSemidef := by
  have x : ((1 - q • screen clock law Set.univ).submatrix label label) = 1 - q • raw := by
    have e := Matrix.submatrix_one (α := ℂ) label bijective.1
    ext i j
    simp only [submatrix_apply,Matrix.sub_apply,Matrix.smul_apply,raw]
    rw [show (1 : CMat clock.active) (label i) (label j) = (1 : CMat (Fin 3)) i j
      from congrArg (fun M => M i j) e]
  have u : 1 - q • centered = U.val * (1 - q • raw) * U.valᴴ := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,SignalRead.right,Matrix.mul_smul,
      Matrix.smul_mul,centered]
  rw [fits,index_iff,x,u]
  constructor
  · exact fun h => h.mul_mul_conjTranspose_same _
  intro h
  have t := h.conjTranspose_mul_mul_same U.val
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,SignalRead.left,Matrix.one_mul,
    Matrix.mul_assoc,SignalRead.left,Matrix.mul_one] at t

end Example

end
end RemoteTime
