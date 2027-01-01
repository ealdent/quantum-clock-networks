import TorusFluctODERows

/-!
# A polynomial bound for the influence of distant entries

After `k` substitutions a row at total index `p` has at most reached level `p+k`.
The products of the linear row bounds combine with the time integrations to give
a binomial coefficient. No derivative estimate uniform in all the indices is used.
-/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter
open scoped Topology ComplexConjugate

namespace Comparison

variable {K s : ℝ} {p q : ℕ}

def majorant (K : ℝ) (p k : ℕ) (s : ℝ) : ℝ :=
  2 * ((p+k).choose k : ℝ) * (K*s)^k

theorem majorant_mono (hK : 0 ≤ K) (hs : 0 ≤ s) (hp : p ≤ q) (k : ℕ) :
    majorant K p k s ≤ majorant K q k s := by
  unfold majorant
  have h : ((p+k).choose k : ℝ) ≤ ((q+k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_le_choose k (Nat.add_le_add_right hp k)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity)

private theorem coefficient (p k : ℕ) :
    ((p+(k+1)).choose (k+1) : ℝ) * ((k:ℝ)+1) =
      ((p:ℝ)+1) * ((p+1+k).choose k : ℝ) := by
  have h : (p+(k+1)).choose (k+1) * (k+1) = (p+1) * (p+1+k).choose k := by
    rw [show p+1+k = p+k+1 by omega, ← Nat.add_assoc, ← Nat.succ_mul_choose_eq, Nat.mul_comm,
      Nat.choose_mul_succ_eq, show p+k+1-k = p+1 by omega, Nat.mul_comm]
  exact_mod_cast h

theorem majorant_deriv (K : ℝ) (p k : ℕ) (s : ℝ) :
    HasDerivAt (majorant K p (k+1))
      (K * ((p:ℝ)+1) * majorant K (p+1) k s) s := by
  apply ((((hasDerivAt_id' s).const_mul K).fun_pow (k+1)).const_mul
    (2 * ((p+(k+1)).choose (k+1) : ℝ))).congr_deriv
  rw [Nat.succ_sub_one, Nat.cast_succ, majorant]
  linear_combination 2 * (K * s) ^ k * K * coefficient p k

def radius (K : ℝ) : ℝ := 1 / (4*K)

theorem radius_pos (hK : 0 < K) : 0 < radius K := by
  unfold radius
  positivity

theorem radius_le_one (hK : 1 ≤ K) : radius K ≤ 1 := by
  unfold radius
  exact (div_le_iff₀ (by linarith : 0 < 4*K)).mpr (by linarith)

theorem geometric (hK : 0 < K) (p k : ℕ) (hs : 0 ≤ s) (hr : s ≤ radius K) :
    majorant K p k s ≤ (2 * (2:ℝ)^p) * (1/2:ℝ)^k := by
  have hchoose : ((p+k).choose k : ℝ) ≤ (2:ℝ)^(p+k) := by
    exact_mod_cast Nat.choose_le_two_pow (p+k) k
  have hKs : K*s ≤ 1/4 := by
    rw [radius, le_div_iff₀ (by positivity : 0 < 4*K)] at hr
    linarith
  calc
    majorant K p k s ≤ 2 * (2:ℝ)^(p+k) * (1/4:ℝ)^k := by
      unfold majorant
      exact mul_le_mul (mul_le_mul_of_nonneg_left hchoose (by norm_num))
        (pow_le_pow_left₀ (by positivity) hKs k) (by positivity) (by positivity)
    _ = _ := by
      rw [pow_add, ← mul_assoc 2 ((2:ℝ)^p), mul_assoc _ ((2:ℝ)^k), ← mul_pow]
      norm_num

theorem majorant_small (hK : 0 < K) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ radius K → majorant K p k s ≤ ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (show 0 < ε / (2 * (2:ℝ)^p) by positivity) (show (1/2:ℝ) < 1 by norm_num)
  refine ⟨k, fun s hs hr => (geometric hK p k hs hr).trans ?_⟩
  rw [mul_comm]
  exact ((lt_div_iff₀ (by positivity : 0 < 2 * (2:ℝ)^p)).mp hk).le

#print axioms majorant_deriv
#print axioms geometric
#print axioms majorant_small

end Comparison

end ADM.Quantum.Osgood.Fluct
