import SliceFluxGradient

/-! # The radiative polarization is an eigenvector of the principal symbol -/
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
def symbol (p : Lattice) : Vec R := fun i => algebraMap ℝ R (p i:ℝ)

theorem cross_symbol (p : Lattice) (A : Tensor ℝ) (f : R) :
    cross (symbol p) (field A f) = field (turn p A) f := by
  funext i j
  fin_cases i <;>
    simp [cross,symbol,field,turn,Algebra.smul_def] <;> ring

theorem field_smul (z : ℝ) (A : Tensor ℝ) (f : R) :
    field (z • A) f = z • field A f := by
  funext i j
  simp [field,smul_smul]

theorem eigen (hp : p ≠ 0) (d : Fin 2) (f : R) :
    pencil (symbol p) (times (plane p d) f) = (freq p) • times (plane p d) f := by
  simp only [pencil_apply,times,cross_symbol,first_curl hp,second_curl hp,
    field_smul,Prod.smul_mk]
  congr 1
  funext i j
  simp [neg_smul]

theorem along (hp : p ≠ 0) (d : Fin 2) (F : Data) (f : R) :
    ∑ i, (p i:ℝ) • crossing i F (times (plane p d) f) =
      (freq p) • dot F (times (plane p d) f) := by
  have h := pencil_sym (symbol p) F (times (plane p d) f)
  rw [pencil_current,eigen hp] at h
  simp only [dot,Prod.smul_fst,Prod.smul_snd,pair_scale,← smul_add] at h ⊢
  simpa only [Algebra.smul_def,symbol] using h

#print axioms cross_symbol
#print axioms field_smul
#print axioms eigen
#print axioms along

end ADM.Slice.GraphFlux
