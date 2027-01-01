import GowdySpectrumResolvent

/-!
# Finitely many physical occupations below each energy

No cutoff enters the operator. An energy bound controls an integer
partition weight, hence both the support and the occupation numbers.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048


namespace Occupation

def weight (w : Pattern) : ℕ := ∑ i ∈ w.support, (i+1) * Circular.count (w i)

theorem count_pos {w : Pattern} {i : ℕ} (hi : i ∈ w.support) :
    0 < Circular.count (w i) := by
  unfold Circular.count
  by_contra! h
  apply Finsupp.mem_support_iff.mp hi
  exact Prod.ext (show (w i).1 = 0 by omega) (show (w i).2 = 0 by omega)

theorem weight_term (w : Pattern) (i : ℕ) : (i+1) * Circular.count (w i) ≤ weight w := by
  by_cases hi : i ∈ w.support
  · exact Finset.single_le_sum (f := fun j => (j+1)*Circular.count (w j))
      (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    simp [Circular.count]

theorem count_le_weight (w : Pattern) (i : ℕ) : Circular.count (w i) ≤ weight w :=
  le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos i)) (weight_term w i)

theorem after_weight (w : Pattern) (i : ℕ) (hi : weight w ≤ i) : w i = 0 := by
  by_contra hn
  have he := Nat.le_mul_of_pos_right (i+1) (count_pos (Finsupp.mem_support_iff.mpr hn))
  exact (Nat.not_succ_le_self _) (he.trans ((weight_term w i).trans hi))

theorem finite_weight (N : ℕ) : {w : Balanced | weight w.val ≤ N}.Finite := by
  let S := {w : Balanced | weight w.val ≤ N}
  have he (w : S) (i : ℕ) : (w.val.val i).1 + (w.val.val i).2 ≤ N :=
    (count_le_weight _ _).trans w.property
  let f : S → Fin N → Fin (N+1) × Fin (N+1) :=
    fun w i => (⟨(w.val.val i).1,by have := he w i; omega⟩,
      ⟨(w.val.val i).2,by have := he w i; omega⟩)
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    by_cases hi : i < N
    · have e := congrFun h ⟨i,hi⟩
      exact Prod.ext (congrArg (fun u => u.1.val) e) (congrArg (fun u => u.2.val) e)
    · exact (after_weight x.val.val i (le_trans x.property (le_of_not_gt hi))).trans
        (after_weight y.val.val i (le_trans y.property (le_of_not_gt hi))).symm
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

end Occupation
open Occupation

theorem positive_period : 0 < Back.period := by unfold Back.period; positivity

namespace Strict
variable {A : Prescription} (h : Strict A)

theorem resolution : Diagonal A.metricMean h.eigenbasis (eigenvalue A) :=
  ⟨A.metric_closed,fun x y => (A.metric_symmetric x y).symm,h.eigen_graph⟩

theorem metric_domain (x : fixed) : x ∈ A.metricMean.domain ↔
    Summable (fun z => ‖(eigenvalue A z:ℂ) * ⟪h.eigenbasis z,x⟫_ℂ‖^2) :=
  h.resolution.domain x

theorem metric_coefficients (x y : fixed) : (x,y) ∈ A.metricMean.graph ↔
    ∀ z, ⟪h.eigenbasis z,y⟫_ℂ = (eigenvalue A z:ℂ) * ⟪h.eigenbasis z,x⟫_ℂ :=
  h.resolution.graph x y

end Strict

variable {s a t : ℝ} (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (hat : a < t)
include hat

theorem excess_lower (w : Pattern) :
    (t-a) * Occupation.weight w ≤ excess (accumulated hs ha ht) w := by
  unfold Occupation.weight excess
  rw [Nat.cast_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Nat.cast_mul,←mul_assoc,Nat.cast_add,Nat.cast_one]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change (t-a) * freq i ≤ 2 * frequency (integrated (freq i) s a t)
  linarith [integrated_frequency (freq_pos i) hs ha hat]

theorem finite_sublevel (R : ℝ) :
    {z : Balanced | eigenvalue (accumulated hs ha ht) z ≤ R}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((R * Back.period - bottom (accumulated hs ha ht))/(t-a))
  refine (finite_weight N).subset ?_
  intro w hw
  change eigenvalue _ _ ≤ R at hw
  rw [eigenvalue,div_le_iff₀ positive_period] at hw
  rw [div_lt_iff₀ (sub_pos.mpr hat)] at hN
  have he : (Occupation.weight w.val : ℝ) < N := by
    apply (mul_lt_mul_iff_right₀ (sub_pos.mpr hat)).mp
    linarith [excess_lower hs ha ht hat w.val]
  exact (Nat.cast_lt.mp he).le

theorem finite_window (R : ℝ) :
    {z : Balanced | |eigenvalue (accumulated hs ha ht) z| ≤ R}.Finite :=
  (finite_sublevel hs ha ht hat R).subset fun w e =>
    (le_abs_self (eigenvalue (accumulated hs ha ht) w)).trans e

theorem forward_spectrum (z : ℂ) :
    ¬InResolvent (accumulated hs ha ht).metricMean z ↔
      ∃ w : Balanced, (eigenvalue (accumulated hs ha ht) w:ℂ) = z := by
  have h := (strict hs ha ht hat).resolution
  rw [h.spectrum (finite_window hs ha ht hat),h.eigenvalue_iff]

#print axioms Occupation.finite_weight
#print axioms Strict.metric_domain
#print axioms Strict.metric_coefficients
#print axioms finite_sublevel
#print axioms forward_spectrum
end ADM.Gowdy.Operator.Spectrum
