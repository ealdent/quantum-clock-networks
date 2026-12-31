import SliceFluxFlatSigns

/-! # Horizontal impulse symbol with both TT denominators cancelled -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff Real
open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_neg freq_pos freq_sq orthogonalPartner
  mean_product phase_quarter d_sine d_cosine)
open Quantum.LocalHessian (sine cosine sine_eval cosine_eval phase)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
namespace Flat

open Tidal.Projector (cubic cubic_expand cubic_eq cubic_skew lattice_curl_sum)
variable {p : Lattice}

def vector (p : Lattice) : Vec ℝ := fun i => (p i:ℝ)

def sign (b : Bool) : ℝ := if b then -1 else 1

private theorem polar_sum (hp : p ≠ 0) (i j m n : I) :
    (∑ d, freq p ^ 3 / 2 * (plane p d).2 i j * (plane p d).1 m n) =
    cubic (vector p) i j m n := by
  have e : Tidal.Projector.sq (vector p) = freq p ^ 2 := (freq_sq p).symm
  have hu (d : Fin 2) :
      turn p (pol p d) i j = freq p * (plane p d).2 i j :=
    congrFun (congrFun (first_curl hp d) i) j
  rw [← cubic_eq,e,show Tidal.Projector.curlPi (vector p) i j m n =
      (∑ d, turn p (pol p d) i j * pol p d m n)/2 from (lattice_curl_sum hp i j m n).symm,
    Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [hu d,show pol p d = (plane p d).1 from rfl]
  ring

theorem symbol (hp : p ≠ 0) (b : Bool) (i j m n : I) :
    (∑ d, -(freq p ^ 3 / 2) * side b (plane p d) i j * side (!b) (plane p d) m n) =
    sign b * cubic (vector p) i j m n := by
  cases b
  · rw [cubic_skew, ← polar_sum hp]
    simp only [sign,side,Bool.not_false,Bool.false_eq_true,if_false,if_true,one_mul,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  · rw [← polar_sum hp]
    simp only [sign,side,Bool.not_true,Bool.false_eq_true,if_false,if_true,neg_mul,one_mul,
      Finset.sum_neg_distrib]

def symbolRead (p : Lattice) (r : ℝ) (A : Tensor R) (i j : I) : ℝ :=
  ∑ m, ∑ n, cubic (vector p) i j m n * avg (cosine p r * A m n)

theorem weak (s : ℝ) (F : Data) (b : Bool) (i j : I) (p : Lattice) (r : ℝ) :
    avg (sine p r * side b (response (flat_space s) (flat s) F) i j) =
      sign b * symbolRead p r (side (!b) F) i j := by
  by_cases hp : p = 0
  · subst p
    rw [zero_mean]
    simp [symbolRead,cubic_expand,vector]
  rw [mixed_sum s F b i j hp]
  simp only [row,symbolRead,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [← mul_assoc (sign b),← symbol hp,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  ring

#print axioms symbol
#print axioms weak
end Flat
end ADM.Slice.GraphFlux
