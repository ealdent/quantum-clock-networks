import Formal.ClockDateReaderSquares

/-!
Form a complete measurement on the full space by assigning the unused positive remainder to one chosen label.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateReader
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}


def base (P : I → Mat Z) := ∑ i, P i

def part (P : I → Mat Z) (i : I) :=
  factor (base P) * P i * factor (base P)

def idle (P : I → Mat Z) := 1 - factor (base P) * base P * factor (base P)

def filled (P : I → Mat Z) (o i : I) := part P i + if o = i then idle P else 0

def reader (P : I → Mat Z) (o i : I) := op (filled P o i)

theorem positive (h : ∀ i, (P i).PosSemidef) : (base P).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (sum_nonneg fun i _ => (h i).nonneg)

theorem extra (h : ∀ i, (P i).PosSemidef) (o i : I) :
    (if o = i then idle P else 0).PosSemidef := by
  split
  · exact complement (positive h)
  exact Matrix.PosSemidef.zero

theorem valid (h : ∀ i, (P i).PosSemidef) (o i : I) :
    (filled P o i).PosSemidef :=
  (piece (positive h) (h i)).add (extra h o i)

theorem complete (P : I → Mat Z) (o : I) : ∑ i, filled P o i = 1 := by
  simp only [filled,part,sum_add_distrib,sum_ite_eq,mem_univ,if_true,← sum_mul,← mul_sum]
  exact add_sub_cancel _ _

theorem povm (h : ∀ i, (P i).PosSemidef) (o : I) : Reservoir.POVM (reader P o) := by
  refine Reservoir.assembled _ (fun i => BinarySign.symmetric (valid h o i).isHermitian)
    (fun i u => ?_) (fun u v => ?_)
  · rw [← prob_ray,probability,reader,op,LinearMap.toMatrix'_toLin']
    exact (ProgramPacking.trace_product (valid h o i) (ray_psd u)).1
  rw [← Monitor.matrix_sum]
  simp only [reader,op,← map_sum,complete,Matrix.toLin'_one]
  rfl

theorem conserves (h : ∀ i, (P i).PosSemidef) (c : ∀ i, Commute H (P i)) (o i : I) :
    Commute H (mat (reader P o i)) := by
  have x : Commute H (base P) := Commute.sum_right univ P H fun j _ => c j
  have y := commute (positive h) x
  have z : Commute H (idle P) :=
    (Commute.one_right _).sub_right ((y.mul_right x).mul_right y)
  have t : Commute H (part P i) := (y.mul_right (c i)).mul_right y
  rw [reader,BinarySign.matrix,filled]
  split
  · exact t.add_right z
  rw [add_zero]
  exact t

end ClockNetwork.DateReader
