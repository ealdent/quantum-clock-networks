import ModularTime.TunedClock
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! A strict lower bound on the lattice partition sum from Poisson
summation. The dual terms beyond the origin are strictly positive. -/
namespace ModularTime.Lattice
open Real Finset PathClock PathMoments Matrix DateBit SignalInfo SignalRead MeasureTheory
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {n d : ℕ} {L : ℝ}
open Filter Topology

theorem summable (a : ℝ) (h : 0 < a) :
    Summable (fun k : ℤ => exp (-a*(k:ℝ)^2)) := by
  have t : Summable fun k : ℕ => exp (-a*(k:ℝ)^2) := by
    apply Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) _
      (Real.summable_pow_mul_exp_neg_nat_mul 0 h)
    intro k
    rw [pow_zero,one_mul,exp_le_exp]
    have m : (k:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast (show k ≤ k^2 by nlinarith)
    exact mul_le_mul_of_nonpos_left m (neg_nonpos.mpr h.le)
  rw [summable_int_iff_summable_nat_and_neg]
  simp only [Int.cast_natCast,Int.cast_neg,neg_sq]
  exact ⟨t,t⟩

theorem theta {a : ℝ} (h : 0 < a) :
    1/√a < ∑' k : ℤ, exp (-π*a*(k:ℝ)^2) := by
  rw [Real.tsum_exp_neg_mul_int_sq h,Real.sqrt_eq_rpow]
  have v : Summable (fun k : ℤ => exp (-π/a*(k:ℝ)^2)) := by
    simpa only [neg_div] using summable (π/a) (by positivity)
  have m := v.sum_le_tsum ({0,1} : Finset ℤ) (fun _ _ => (exp_pos _).le)
  have n : 1 < ∑' k : ℤ, exp (-π/a*(k:ℝ)^2) := by
    apply lt_of_lt_of_le _ m
    simp [exp_pos]
  exact lt_mul_of_one_lt_right (by positivity) n

theorem lower {b : ℝ} (lo : 0 < L) (hb : 0 < b) :
    lead L - b*L^2 ≤ log (1/√(4*π*b)) := by
  have v := log_le_sub_one_of_pos (by positivity : 0 < 2*b*L^2)
  have q : 1/√(4*π*b) = L/√(2*π) / √(2*b*L^2) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow,one_pow,Real.sq_sqrt (by positivity),div_pow,div_pow,
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [q,log_div (by positivity) (by positivity),Real.log_sqrt (by positivity),lead]
  linarith only [v]

theorem finite_at_positive {b : ℝ} (lo : 0 < L) (hb : 0 < b) :
    ∃ s : Finset ℤ, exp (lead L-b*L^2) < Z s b := by
  let a := 4*π*b
  have u : 0 < a := by unfold a;positivity
  have w (k : ℤ) : boltz b k = exp (-π*a*(k:ℝ)^2) := by
    unfold boltz level a
    ring_nf
  have t : Summable (boltz b) := by
    simp_rw [show boltz b = _ from funext w,neg_mul]
    simpa only [neg_mul] using summable (π*a) (by positivity)
  have e : exp (lead L-b*L^2) < ∑' k, boltz b k := by
    rw [show boltz b = _ from funext w]
    exact ((Real.exp_le_exp.mpr (lower lo hb)).trans_eq (exp_log (by positivity))).trans_lt
      (theta u)
  exact (t.hasSum.eventually (lt_mem_nhds e)).exists

end
end ModularTime.Lattice
