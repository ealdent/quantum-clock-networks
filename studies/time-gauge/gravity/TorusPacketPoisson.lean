import TorusRay

/-! # A Poisson atom at an integer multiple rounded from a real inverse Planck scale -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}

/-- n copies of a neutral count vector with common denominator q. -/
def rounds (q : ℕ) (h : ℝ) := ⌊h⁻¹ / (q:ℝ)⌋₊

theorem rounds_tend {q : ℕ} (hq : 0 < q) :
    Tendsto (rounds q) (𝓝[>] (0:ℝ)) atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.atTop_div_const
    (show 0 < (q:ℝ) by positivity))

theorem rounds_bound {q : ℕ} (hq : 0 < q) {h : ℝ} (hh : 0 < h) :
    (rounds q h : ℝ) ≤ h⁻¹ :=
  (Nat.floor_le (show 0 ≤ h⁻¹/(q:ℝ) by positivity)).trans
    (div_le_self (by positivity) (by exact_mod_cast hq))

/-- An elementary bound on n! in a form that also works at zero count.
The elementary induction follows the estimate used for equal means in TorusProjectionBound. -/
private theorem cap (n : ℕ) :
    (n.factorial : ℝ) ≤ 4 * ((n:ℝ)+1) * Real.exp (-(n:ℝ)) * (n:ℝ)^n := by
  have strong {k : ℕ} (hk : 1 ≤ k) :
      (k.factorial : ℝ) ≤ 4 * Real.exp (-(k:ℝ)) * (k:ℝ)^(k+1) := by
    induction k, hk using Nat.le_induction with
    | base =>
      have y := Real.one_sub_div_pow_le_exp_neg (n:=2) (t:=1) (by norm_num)
      norm_num at y ⊢
      linarith
    | succ k _ ih =>
      have y : (k:ℝ)^(k+1) ≤ Real.exp (-1) * (↑(k+1):ℝ)^(k+1) := by
        rw [← div_le_iff₀ (by positivity),← div_pow,
          show (k:ℝ) / ↑(k+1) = 1 - 1 / ↑(k+1) by push_cast; field_simp; ring]
        exact Real.one_sub_div_pow_le_exp_neg (by simp)
      rw [Nat.factorial_succ,Nat.cast_mul,pow_succ _ (k+1)]
      calc
        _ ≤ (↑(k+1):ℝ) * (4 * Real.exp (-(k:ℝ)) *
          (Real.exp (-1)*(↑(k+1):ℝ)^(k+1))) := by
          exact mul_le_mul_of_nonneg_left
            (ih.trans (mul_le_mul_of_nonneg_left y (by positivity))) (by positivity)
        _ = _ := by
          rw [show -(↑(k+1):ℝ) = -(k:ℝ) + (-1) by push_cast; ring,Real.exp_add]
          ring
  rcases n.eq_zero_or_pos with rfl | hn
  · norm_num
  refine (strong hn).trans ?_
  rw [pow_succ]
  calc
    _ = 4 * (n:ℝ) * Real.exp (-(n:ℝ)) * (n:ℝ)^n := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right zero_le_one

def premium (m : ℕ) := ((m:ℝ)+1) * Real.exp (m:ℝ)

theorem premium_pos (m : ℕ) : 0 < premium m := by unfold premium; positivity

/-- The mean need not be an integer. The cost of rounding has a fixed factor
depending only on m and a polynomial factor in n. -/
theorem poisson (m n : ℕ) {x : ℝ} (hl : (n:ℝ) * m ≤ x) (hu : x ≤ ((n:ℝ)+1) * m) :
    1 ≤ premium m * (4 * ((n:ℝ)+1)) *
      (Real.exp (-x) * (x^(n*m) / ((n*m).factorial : ℝ))) := by
  have hx : 0 ≤ x := (by positivity : 0 ≤ (n:ℝ)*m).trans hl
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  refine (cap (n*m)).trans ?_
  rw [Nat.cast_mul]
  have hm : (n:ℝ)*m+1 ≤ ((m:ℝ)+1)*(n+1) := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have he : Real.exp (-((n:ℝ)*m)) ≤ Real.exp (m:ℝ) * Real.exp (-x) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  calc
    _ ≤ 4 * (((m:ℝ)+1)*(n+1)) * (Real.exp (m:ℝ) * Real.exp (-x)) * x^(n*m) := by gcongr
    _ = _ := by unfold premium; ring

def price (μ : Occ S) : ℝ := ∏ i, premium (μ.count i)

theorem price_pos (μ : Occ S) : 0 < price μ :=
  Finset.prod_pos fun _ _ => premium_pos _

#print axioms rounds_tend
#print axioms poisson

end ADM.Quantum.AntiWick.Infinite.Packet
