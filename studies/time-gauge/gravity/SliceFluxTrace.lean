import SliceFluxCurrent

/-! # The flux pairs actual fields on a graph -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
/-- A smooth periodic electric and magnetic tensor on a surface. -/
abbrev Data := Tensor R × Tensor R

def field (A : Tensor ℝ) (f : R) : Tensor R := fun i j => A i j • f

def times (A : Polarization) (f : R) : Data := (field A.1 f,field A.2 f)

/-- The curl symbol of a spatial coordinate axis, acting on the first index. -/
def rotate (i : I) (A : Tensor R) : Tensor R :=
  let p := basisVector i
  fun l j =>
    ![(p 1:ℝ) • A 2 j - (p 2:ℝ) • A 1 j,
      (p 2:ℝ) • A 0 j - (p 0:ℝ) • A 2 j,
      (p 0:ℝ) • A 1 j - (p 1:ℝ) • A 0 j] l

theorem rotate_field (i : I) (A : Tensor ℝ) (f : R) :
    rotate i (field A f) = field (turn (basisVector i) A) f := by
  funext l j
  fin_cases l <;> simp [rotate,field,turn,smul_smul,sub_smul]

theorem pair_field (A B : Tensor ℝ) (f g : R) :
    pair (field A f) (field B g) = pair A B • (f*g) := by
  simp only [field,pair,smul_mul_assoc,mul_smul_comm,smul_smul,Finset.sum_smul]
  simp only [mul_comm]

def dot (F G : Data) := pair F.1 G.1 + pair F.2 G.2

def crossing (i : I) (F G : Data) :=
  pair (rotate i F.1) G.2 + pair (rotate i G.1) F.2

def density (T : R) (F G : Data) :=
  dot F G - ∑ i, chart.d i T * crossing i F G

def flux (T : R) (F G : Data) : ℝ := avg (density T F G)

theorem density_times (T : R) (A B : Polarization) (f g : R) :
    density T (times A f) (times B g) = face T (energy A B) (transfer A B) * (f*g) := by
  simp only [density,dot,crossing,times,rotate_field,pair_field,face,energy,slope,transfer,
    sub_mul,Finset.sum_mul,smul_mul_assoc,one_mul]
  simp only [mul_comm g f,← add_smul,mul_smul_comm]

#print axioms rotate_field
#print axioms pair_field
#print axioms density_times

end ADM.Slice.GraphFlux
