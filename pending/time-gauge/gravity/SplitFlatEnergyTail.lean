import SplitFlatEnergyDegrees

/-! # Uniform quadratic tail after cancellation of degrees zero and one -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open Cost
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}

variable {r : ℕ} {b d : ℝ}

/-- The prefactor depends only on the common stencil radius and degree set. -/
def tailConst (r : ℕ) (S : Finset ℕ) : ℝ :=
  Real.sqrt (∑ k ∈ S, (energyConst r k)^2)

theorem tailConst_nonneg (r : ℕ) (S : Finset ℕ) : 0 ≤ tailConst r S :=
  Real.sqrt_nonneg _

private theorem power_estimate (c : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hd : d^2 * count n ≤ 1) :
    ‖(d : ℂ)^k‖^2 * (c * Real.sqrt (count n) * Real.sqrt (count n)^k * b)^2 ≤
      c^2 * count n * (d^2 * count n)^2 * b^2 := by
  have hc := count_pos n
  have he : (d^2 * count n)^k ≤ (d^2 * count n)^2 :=
    pow_le_pow_of_le_one (by positivity) hd hk
  have h (x : ℝ) : (x^k)^2 = (x^2)^k := by rw [← pow_mul, mul_comm k, pow_mul]
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, h, sq_abs, mul_pow _ b, mul_pow,
    mul_pow, h (Real.sqrt (count n)), Real.sq_sqrt hc.le]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ c^2 * count n)) (sq_nonneg b))
  rw [mul_pow (d^2) (count n) k]
  exact le_of_eq (by ring)

theorem block_sum_tail (S : Finset ℕ) (P : ℕ → Cell n → Chart n Slot)
    (hk : ∀ k ∈ S, 2 ≤ k) (hd : d^2 * count n ≤ 1) (hb : 0 ≤ b)
    (hm : ∀ k ∈ S, ∀ x, Cost.mass (P k x) ≤ b)
    (hl : ∀ k ∈ S, ∀ x, (P k x).On (fun l => l.length = k))
    (hs : ∀ k ∈ S, ∀ x, (P k x).On (fun l => ∀ v ∈ l, Cost.Within r x v.1)) :
    ‖Finite.embed (∑ k ∈ S, (d : ℂ)^k • ∑ x, (P k x).wick (Fock n) 1)‖ ≤
      tailConst r S * Real.sqrt (count n) * (d^2 * count n) * b := by
  have hc := count_pos n
  have ht := tailConst_nonneg r S
  apply le_of_sq_le_sq _ (by positivity)
  refine (block_sum_degrees S (fun k => (d : ℂ)^k) P (fun _ => b)
    (fun k h => lt_of_lt_of_le (by decide) (hk k h)) hm hl hs).trans ?_
  rw [mul_pow _ b, mul_pow _ (d^2 * count n), mul_pow _ (Real.sqrt (count n)),
    Real.sq_sqrt hc.le, tailConst, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Finset.sum_mul]
  exact sum_le_sum fun k h => power_estimate _ k (hk k h) hd

theorem block_average_tail (S : Finset ℕ) (P : ℕ → Cell n → Chart n Slot)
    (hk : ∀ k ∈ S, 2 ≤ k) (hd : d^2 * count n ≤ 1) (hb : 0 ≤ b)
    (hm : ∀ k ∈ S, ∀ x, Cost.mass (P k x) ≤ b)
    (hl : ∀ k ∈ S, ∀ x, (P k x).On (fun l => l.length = k))
    (hs : ∀ k ∈ S, ∀ x, (P k x).On (fun l => ∀ v ∈ l, Cost.Within r x v.1)) :
    ‖Finite.embed ((count n : ℂ)⁻¹ •
      ∑ k ∈ S, (d : ℂ)^k • ∑ x, (P k x).wick (Fock n) 1)‖ ≤
      tailConst r S * Real.sqrt (count n) * d^2 * b := by
  have hc := count_pos n
  rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc, inv_mul_le_iff₀ hc]
  exact (block_sum_tail S P hk hd hb hm hl hs).trans_eq (by ring)

#print axioms tailConst
#print axioms tailConst_nonneg
#print axioms block_sum_tail
#print axioms block_average_tail

end ADM.Split.FlatPair
