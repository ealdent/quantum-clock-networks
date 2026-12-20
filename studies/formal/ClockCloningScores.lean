import Formal.ClockCloningFilters

/-!
The equal-scale filters give precisely the stationary-clock pair
of fidelities, using the same real parameter and tick count.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

theorem relate (d : ℕ) [NeZero d] (a : ℝ) : (d:ℝ)*volume d a = Witness.size d a := by
  rw [volume,Witness.size,resource,mul_sum]
  apply sum_congr rfl
  intro q _
  have t : 0 < (Witness.count q:ℝ) := Nat.cast_pos.mpr (count_pos q)
  rw [Witness.capacity,inv_div,perEntry]
  field_simp

theorem gathered (b : Bool) (q : ZMod d) :
    (filters d a b).total q = (((Witness.price a q)⁻¹ / Real.sqrt (peak d a):ℝ):ℂ) := by
  rw [← Piece.row_sum]
  have t (i : ZMod d) (g : i ∈ (filters d a b).group q) :
      (filters d a b).z q i = (amplitudeAt a q:ℂ) := if_pos g
  rw [sum_congr rfl t,sum_const,nsmul_eq_mul,
    show ((filters d a b).group q).card = Witness.count q from length b q]
  have p : (Witness.count q:ℝ) ≠ 0 := (Nat.cast_pos.mpr (count_pos q)).ne'
  rw [← Complex.ofReal_natCast,← Complex.ofReal_mul,amplitudeAt,perEntry,← mul_div_assoc,
    mul_div_cancel₀ _ p]

theorem pair_value (h : 0 ≤ a) (b : Bool) :
    (filters d a b).first = lengthSq (d:=d) (Witness.price a) / peak d a := by
  simp only [Piece.first,weight,gathered,Complex.normSq_ofReal,lengthSq,← sq,
    div_pow,Real.sq_sqrt (peak_pos h).le,← sum_div]

theorem joint_value (h : 0 ≤ a) (b : Bool) :
    (filters d a b).joint = (totalPrice d a)^2 / peak d a := by
  simp only [Piece.joint,gathered,← Complex.ofReal_sum,Complex.normSq_ofReal,← sq,← sum_div,
    div_pow,Real.sq_sqrt (peak_pos h).le,totalPrice]

theorem pair_score (h : 0 ≤ a) :
    Ensemble.localScore (filters d a) = accuracy d a := by
  rw [Ensemble.localScore,Ensemble.single,Fintype.sum_bool,pair_value h,pair_value h,
    size_formula h,agreement_formula,← relate,← two_mul]
  have p := volume_pos (d:=d) h
  have c := peak_pos (d:=d) h
  have u := Ensemble.dp d
  field_simp

theorem both_score (h : 0 ≤ a) :
    Ensemble.jointScore (filters d a) = optimum d a := by
  rw [Ensemble.jointScore,Ensemble.both,Fintype.sum_bool,joint_value h,joint_value h,
    size_formula h,← two_mul,optimal_score h,value h,← relate]
  change _ = totalPrice d a / d * (totalPrice d a / _)
  have p := volume_pos (d:=d) h
  have c := peak_pos (d:=d) h
  have u := Ensemble.dp d
  field_simp

end ClockNetwork.Cloning
