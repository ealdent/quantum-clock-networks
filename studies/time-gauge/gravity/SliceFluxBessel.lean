import SliceFluxPositive

/-! # No unresolved high frequency can evade the surface norm -/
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
def project (T : R) (V : Finset Index) (F : Data) :=
  ∑ i ∈ V, coefficient T i F • wave T i

theorem read_project (T : R) {V : Finset Index} {i : Index} (hi : i ∈ V) (F : Data) :
    coefficient T i (project T V F) = coefficient T i F := by
  rw [project,map_sum]
  simp only [map_smul,coefficient_wave,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',if_pos hi]

theorem test_wave (T : R) (F : Data) (i : Index) :
    test T F (wave T i) = 2 * coefficient T i F := by
  rw [test_apply,flux_sym,coefficient,LinearMap.smul_apply,test_apply,smul_eq_mul]
  ring

theorem partial_pair (T : R) (V : Finset Index) (F G : Data) :
    flux T (project T V F) G =
      2 * (∑ i ∈ V, coefficient T i F * coefficient T i G) := by
  rw [← test_apply,project,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,test_wave,mul_left_comm]

theorem bessel (h : Spacelike T) (V : Finset Index) (F : Data) :
    2 * (∑ i ∈ V, (coefficient T i F)^2) ≤ flux T F F := by
  have hs (G H U : Data) : flux T (G-H) U = flux T G U - flux T H U :=
    map_sub (test T U) G H
  have ht (G H U : Data) : flux T G (H-U) = flux T G H - flux T G U := by
    rw [flux_sym,hs,flux_sym T H,flux_sym T U]
  have hl := flux_nonneg h (F-project T V F)
  rw [hs,ht,ht,flux_sym T F (project ..),partial_pair,partial_pair] at hl
  have hp : ∑ i ∈ V, coefficient T i F * coefficient T i (project T V F) =
      ∑ i ∈ V, coefficient T i F * coefficient T i F :=
    Finset.sum_congr rfl fun _ hi => by rw [read_project T hi]
  rw [hp,sub_self,sub_zero] at hl
  simpa only [sq] using sub_nonneg.mp hl

theorem square_sum (h : Spacelike T) (F : Data) :
    Summable (fun i => (coefficient T i F)^2) := by
  apply summable_of_sum_le (fun i => sq_nonneg (coefficient T i F)) (c:=flux T F F / 2)
  intro V
  linarith only [bessel h V F]

#print axioms read_project
#print axioms test_wave
#print axioms partial_pair
#print axioms bessel
#print axioms square_sum

end ADM.Slice.GraphFlux
