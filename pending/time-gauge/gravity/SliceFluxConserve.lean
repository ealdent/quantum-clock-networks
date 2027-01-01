import SliceFluxFourier

/-! # The surface flux only pairs matching wavevectors -/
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
theorem orthogonality (T : R) {p q : Lattice} (hp : p ≠ 0) (hq : q ≠ 0)
    (r s d : ℝ) (v : Point) (h₁ : radial p v = freq p*d) (h₂ : radial q v = freq q*d) :
    2 * avg (face T d v * (C T (freq p) p r * C T (freq q) q s)) =
      if p = q then d * Real.cos (r-s) else 0 := by
  have hs : radial (p+q) v = (freq p + freq q)*d := by rw [plus,h₁,h₂,add_mul]
  have hd : radial (p-q) v = (freq p - freq q)*d := by rw [minus,h₁,h₂,sub_mul]
  have hn := (add_pos (freq_pos hp) (freq_pos hq)).ne'
  rw [← smul_eq_mul,← map_smul,← mul_smul_comm,C_product,mul_add,map_add,
    Fourier _ _ _ _ _ _ hd,Fourier _ _ _ _ _ _ hs,if_neg (fun h : freq p + freq q = 0 ∧ p+q = 0 => hn h.1),add_zero]
  by_cases he : p = q
  · simp [he]
  rw [if_neg (fun h => he (sub_eq_zero.mp h.2)),if_neg he]

#print axioms orthogonality

end ADM.Slice.GraphFlux
