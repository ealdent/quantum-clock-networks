import LapseOneParts

/-! # Rapid Fourier decay in each nonzero direction -/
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
theorem rapid_power {a : ℕ → ℝ}
    (h : ∀ j : ℕ, ∃ B : ℝ, ∀ n : ℕ, |(n:ℝ)^j * a n| ≤ B) : Rapid a := by
  intro k
  obtain ⟨B,hB⟩ := h (k+1)
  obtain ⟨M,hM⟩ := exists_nat_gt (2 * (2:ℝ)^k * B)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 1] with n hn hn'
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hn₁ : 0 < (n:ℝ) := zero_lt_one.trans_le hp
  have hn₂ : (M:ℝ) ≤ n := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ hn₁
  calc
    (n:ℝ) * |((n:ℝ)+1)^k * a n| ≤ n * |(2*(n:ℝ))^k * a n| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((n:ℝ)+1)^k),
        abs_of_nonneg (by positivity : 0 ≤ (2*(n:ℝ))^k)]
      gcongr; linarith
    _ = 2^k * |(n:ℝ)^(k+1) * a n| := by
      simp only [abs_mul,abs_pow,Nat.abs_cast,abs_of_pos (by norm_num : (0:ℝ)<2)]
      ring
    _ ≤ 2^k * B := mul_le_mul_of_nonneg_left (hB n) (by positivity)
    _ ≤ _ := by linarith

theorem rapid_pair (hp : p ≠ 0) (u : R) :
    Rapid (fun n => avg (u * cosRay p n)) ∧ Rapid (fun n => avg (u * sinRay p n)) := by
  constructor
  · apply rapid_power
    intro j
    obtain ⟨B,_,hb⟩ := powers hp u j
    exact ⟨B,fun n => (hb n).1⟩
  · apply rapid_power
    intro j
    obtain ⟨B,_,hb⟩ := powers hp u j
    exact ⟨B,fun n => (hb n).2⟩
#print axioms rapid_power
#print axioms rapid_pair

end ADM.LapseShell.One
