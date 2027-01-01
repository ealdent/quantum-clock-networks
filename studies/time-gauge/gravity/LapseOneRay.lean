import LapseOneBaire
import LatticeTTBase

/-! # Localized probes in any fixed lattice direction -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory
set_option maxRecDepth 3500

open TorusSpace Quantum
open LocalHessian (Lattice sine cosine sine_eval cosine_eval)
open LatticeTT (d_sine d_cosine)
open JetWard.Regulated (Jets jet jet_step jet_smul jets_mul)
variable {p : Lattice} {m : ℕ}
/-- A fixed direction can be chosen after the order of the bound. -/
def cosRay (p : Lattice) (n : ℕ) := cosine (n • p) 0
def sinRay (p : Lattice) (n : ℕ) := sine (n • p) 0

theorem cosRay_le (p : Lattice) (n : ℕ) (x : Point) :
    |eval x (cosRay p n)| ≤ 1 := Real.abs_cos_le_one _

theorem sinRay_le (p : Lattice) (n : ℕ) (x : Point) :
    |eval x (sinRay p n)| ≤ 1 := Real.abs_sin_le_one _

theorem circle (p : Lattice) (n : ℕ) :
    cosRay p n * cosRay p n + sinRay p n * sinRay p n = 1 := by
  apply eval_ext
  intro x
  rw [cosRay,sinRay,map_add,map_mul,map_mul,sine_eval,cosine_eval,map_one,
    ← pow_two,← pow_two,add_comm,Real.sin_sq_add_cos_sq]

theorem diff_c (i : I) (p : Lattice) (n : ℕ) :
    chart.d i (cosRay p n) = -((n:ℝ)*(p i:ℝ)) • sinRay p n := by
  simp only [cosRay,d_cosine,sinRay,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,Int.cast_mul,Int.cast_natCast]

theorem diff_s (i : I) (p : Lattice) (n : ℕ) :
    chart.d i (sinRay p n) = ((n:ℝ)*(p i:ℝ)) • cosRay p n := by
  simp only [sinRay,d_sine,cosRay,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,Int.cast_mul,Int.cast_natCast]

def freqBound (p : Lattice) := 1 + ∑ i, |(p i:ℝ)|

theorem freq_ge (p : Lattice) : 1 ≤ freqBound p :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem freq_each (p : Lattice) (n : ℕ) (i : I) :
    |(n:ℝ)*(p i:ℝ)| ≤ freqBound p * ((n:ℝ)+1) := by
  rw [abs_mul,Nat.abs_cast,mul_comm]
  apply mul_le_mul _ (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)
    (zero_le_one.trans (freq_ge p))
  exact le_add_of_nonneg_of_le zero_le_one
    (Finset.single_le_sum (f:=fun i => |(p i:ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ _))
#print axioms cosRay_le
#print axioms sinRay_le
#print axioms circle
#print axioms diff_c
#print axioms diff_s
#print axioms freq_ge
#print axioms freq_each

end ADM.LapseShell.One
