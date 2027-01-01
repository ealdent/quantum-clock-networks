import SliceWaveSharpLattice
import ColouredCubicCount
import ColouredCubicFrequency

/-! # Uniform three-dimensional one-particle cost from Parseval and shell counting -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.HalfFock.ColouredCubic (level cost cap constant mem_cap omega_lo)
variable {δ : ℝ}

def mass (δ : ℝ) (k : Momentum) : ℝ := sizes δ k / (2 * freq k)

theorem mass_nonneg (δ : ℝ) (k : Momentum) : 0 ≤ mass δ k :=
  div_nonneg (sizes_nonneg _ _) (mul_nonneg (by norm_num) (freq_pos k).le)

theorem mass_summable (hd : 0 < δ) (hu : δ ≤ 1) : Summable (mass δ) := by
  refine (sizes_sum hd hu 3).summable.of_nonneg_of_le (mass_nonneg _) ?_
  intro k
  exact div_le_self (sizes_nonneg _ _) (by linarith [freq_ge k])

def bound : ℝ := Real.sqrt (256/3 + π^3)

theorem bound_pos : 0 < bound := by unfold bound; positivity

theorem freq_level (k : Momentum) : (2:ℝ)^level k ≤ freq k := by
  simpa [freq,Quantum.HalfFock.ColouredCubic.omega] using omega_lo (m:=1) (by norm_num) k

/-- Sum the inverse frequency up to 1/δ. Above it use the complete, unweighted
    Parseval identity instead of a shell-by-shell tail bound. -/
theorem budget (hd : 0 < δ) (hu : δ ≤ 1) :
    ∑' k, mass δ k ≤ (bound / δ)^2 := by
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((one_le_div hd).mpr hu) (by norm_num : (1:ℝ)<2)
  have hpoint (k : Momentum) :
      mass δ k ≤ (if level k ≤ n then (1/2:ℝ)^level k else 0) + δ * sizes δ k := by
    have h : mass δ k ≤ (1 / freq k) * sizes δ k := by
      rw [one_div,inv_mul_eq_div,mass]
      exact div_le_div_of_nonneg_left (sizes_nonneg _ _) (freq_pos _) (by linarith [freq_pos k])
    split_ifs with hk
    · refine h.trans (le_add_of_le_of_nonneg ?_ (mul_nonneg hd.le (sizes_nonneg _ _)))
      rw [div_pow,one_pow]
      exact (mul_le_of_le_one_right (by have := freq_pos k; positivity) (sizes_le hd hu _)).trans
        (one_div_le_one_div_of_le (by positivity) (freq_level k))
    · rw [zero_add]
      have hf := hn'.le.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (Nat.succ_le_of_lt (not_le.mp hk))).trans (freq_level k))
      rw [div_le_iff₀ hd] at hf
      exact h.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ (freq_pos _)).mpr
        (by rwa [mul_comm])) (sizes_nonneg _ _))
  apply (mass_summable hd hu).tsum_le_of_sum_le
  intro S
  refine (Finset.sum_le_sum (s:=S) fun k _ => hpoint k).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.mul_sum]
  have hfin := (Finset.sum_le_sum_of_subset_of_nonneg
    (s:=S.filter (fun k => level k ≤ n)) (t:=cap n) (f:=fun k => (1/2:ℝ)^level k)
    (fun k hk => mem_cap (Finset.mem_filter.mp hk).2)
    (fun _ _ _ => by positivity)).trans (cost (by norm_num) n)
  have hcost : constant (1/2) * (8*(1/2))^n ≤ (256/3)*(1/δ)^2 := by
    rw [show (8*(1/2):ℝ) = 2^2 by norm_num,← pow_mul,mul_comm 2 n,pow_mul,
      show constant (1/2) = 256/3 by norm_num [constant]]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn 2) (by norm_num)
  have htail := (sizes_sum hd hu 3).summable.sum_le_tsum S (fun k _ => sizes_nonneg _ _)
  rw [(sizes_sum hd hu 3).tsum_eq] at htail
  refine (add_le_add (hfin.trans hcost) (mul_le_mul_of_nonneg_left htail hd.le)).trans ?_
  rw [div_pow bound,bound,Real.sq_sqrt (by positivity)]
  apply le_of_eq
  field_simp

#print axioms budget
end ADM.Slice.WaveSharp
