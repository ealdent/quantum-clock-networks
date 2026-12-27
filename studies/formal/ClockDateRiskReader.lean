import Formal.ClockDateRiskDistance

/-!
Add the null-space projection to one declared outcome of the square-root measurement. This completes the measurement on the entire space, including all energy sectors never occupied by a date.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateRisk
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open DateReader
variable {f g : ℝ → ℝ} {x y η : ℝ} {R K : Mat Z}

def fill (P : I → Mat Z) (o i : I) :=
  raw P i + if o = i then 1 - space (base P) else 0

def pretty (P : I → Mat Z) (o i : I) := op (fill P o i)

theorem extra (h : Family P) (o i : I) :
    (if o = i then 1 - space (base P) else 0).PosSemidef := by
  split
  · exact uncovered (sum_pos h)
  exact Matrix.PosSemidef.zero

theorem valid (h : Family P) (o i : I) : (fill P o i).PosSemidef :=
  (raw_pos h i).add (extra h o i)

theorem povm (h : Family P) (o : I) : Reservoir.POVM (pretty P o) := by
  have t : ∑ i, fill P o i = 1 := by
    simp only [fill,sum_add_distrib,sum_ite_eq,mem_univ,if_true,assemble h,add_sub_cancel]
  refine Reservoir.assembled _ (fun i => BinarySign.symmetric (valid h o i).isHermitian)
    (fun i u => ?_) (fun u v => ?_)
  · rw [← prob_ray,probability,pretty,op,LinearMap.toMatrix'_toLin']
    exact (ProgramPacking.trace_product (valid h o i) (ray_psd u)).1
  rw [← Monitor.matrix_sum]
  simp only [pretty,op,← map_sum,t,Matrix.toLin'_one]
  rfl

theorem conserves (h : Family P) (t : ∀ i, Commute H (P i)) (o i : I) :
    Commute H (mat (pretty P o i)) := by
  have x : Commute H (base P) := Commute.sum_right univ P H fun j _ => t j
  have u : Commute H (normal (base P)) := preserve (sum_pos h).isHermitian x recip
  have v : Commute H (space (base P)) := preserve (sum_pos h).isHermitian x mark
  have w : Commute H (raw P i) := (u.mul_right (t i)).mul_right u
  rw [pretty,BinarySign.matrix,fill]
  split
  · exact w.add_right ((Commute.one_right _).sub_right v)
  rw [add_zero]
  exact w

end ClockNetwork.DateRisk
