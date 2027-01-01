import LapseOneRay

/-! # Uniform bounds on the spatial derivatives of localized rays -/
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
theorem ray_derivative (p : Lattice) (n k : ℕ) (x : Point) :
    ‖jet k (cosRay p n) x‖ ≤ (3*(freqBound p * ((n:ℝ)+1)))^k ∧
    ‖jet k (sinRay p n) x‖ ≤ (3*(freqBound p * ((n:ℝ)+1)))^k := by
  induction k with
  | zero =>
    simp only [jet,norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero]
    exact ⟨cosRay_le p n x,sinRay_le p n x⟩
  | succ k ih =>
    have hf := zero_lt_one.trans_le (freq_ge p)
    rw [pow_succ',mul_assoc 3]
    constructor
    · apply jet_step k _ _ (by positivity)
      intro i
      rw [diff_c,jet_smul,norm_smul,Real.norm_eq_abs,abs_neg]
      exact mul_le_mul (freq_each p n i) ih.2 (norm_nonneg _) (by positivity)
    · apply jet_step k _ _ (by positivity)
      intro i
      rw [diff_s,jet_smul,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (freq_each p n i) ih.1 (norm_nonneg _) (by positivity)

def JetGrowth (f : ℕ → R) (m : ℕ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Jets m (C*((n:ℝ)+1)^m) (f n)

theorem jet_pair (p : Lattice) (m : ℕ) :
    JetGrowth (cosRay p) m ∧ JetGrowth (sinRay p) m := by
  have hf := zero_lt_one.trans_le (freq_ge p)
  have h (n k : ℕ) (hk : k ≤ m) :
      (3 * (freqBound p * ((n:ℝ)+1)))^k ≤ (3*freqBound p)^m * ((n:ℝ)+1)^m := by
    rw [← mul_pow,mul_assoc]
    apply pow_le_pow_right₀ _ hk
    exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_mul_of_one_le_of_one_le (freq_ge p) (le_add_of_nonneg_left (by positivity)))
  exact ⟨⟨_,by exact pow_pos (mul_pos (by norm_num : (0:ℝ)<3) hf) m,fun n k hk x =>
    (ray_derivative p n k x).1.trans (h n k hk)⟩,
    ⟨_,by exact pow_pos (mul_pos (by norm_num : (0:ℝ)<3) hf) m,fun n k hk x =>
    (ray_derivative p n k x).2.trans (h n k hk)⟩⟩

theorem JetGrowth.window {P : ℕ → R} (hp : JetGrowth P m) (e : R) :
    JetGrowth (fun n => P n * e) m := by
  obtain ⟨C,hc,hC⟩ := hp
  obtain ⟨B,hb,hB⟩ := jets_mul m e
  refine ⟨B*C,mul_pos hb hc,fun n => ?_⟩
  rw [mul_assoc]
  exact hB _ (by positivity) _ (hC n)
#print axioms ray_derivative
#print axioms jet_pair
#print axioms JetGrowth.window

end ADM.LapseShell.One
