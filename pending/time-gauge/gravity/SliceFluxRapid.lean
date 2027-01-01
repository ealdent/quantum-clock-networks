import SliceFluxLattice

/-! # Absolute summability in every derivative and finite vacuum variance -/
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
theorem moments (h : Spacelike T) (F : Data) (n : ℕ) :
    Summable (fun i => ν i ^ n * (coefficient T i F)^2) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg
    (pow_nonneg (ν_pos i).le _) (sq_nonneg _)) (fun i => ?_) (rapid h F n)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (ν_floor i) (by omega : n ≤ 4*n))
    (sq_nonneg _)

def Rapid (a : Index → ℝ) : Prop := ∀ n : ℕ, Summable (fun i => ν i ^ n * |a i|)

theorem extracted (h : Spacelike T) (F : Data) :
    Rapid (fun i => coefficient T i F) := by
  intro n
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg
    (pow_nonneg (ν_pos i).le _) (abs_nonneg _)) (fun i => ?_)
    ((moments h F ((n+2)*2)).add fourth)
  have hp := ν_pos i
  let A := ν i ^ (n+2) * |coefficient T i F|
  have he : A^2 = ν i ^ ((n+2)*2) * (coefficient T i F)^2 := by
    unfold A
    rw [mul_pow,sq_abs,pow_mul]
  have hd : A * (1/ν i ^ 2) = ν i ^ n * |coefficient T i F| := by
    unfold A
    rw [pow_add]
    field_simp
  have hh : (1/ν i ^ 2)^2 = 1/ν i ^ 4 := by ring
  dsimp only
  rw [← he,← hd,← hh]
  nlinarith only [sq_nonneg (A-1/ν i ^ 2),sq_nonneg A,sq_nonneg (1/ν i ^ 2)]

theorem Rapid.absolute {a : Index → ℝ} (h : Rapid a) : Summable fun i => |a i| := by
  simpa using h 0

#print axioms moments
#print axioms extracted
#print axioms Rapid.absolute

end ADM.Slice.GraphFlux
