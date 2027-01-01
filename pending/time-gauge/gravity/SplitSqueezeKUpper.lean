import SplitSqueezeBounds

/-! # Uniform all-amplitude bound for the squeezed kinetic vector -/
noncomputable section
namespace ADM.Split.Squeeze
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat FlatPair
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A


private theorem power_bound (t : ℝ) (ht : 0 ≤ t) (k : ℕ) (hk : k ∈ Ico 2 11) :
    t^k ≤ t^2 * (1 + (t^2)^4) := by
  rw [mul_add, mul_one, ← pow_mul, ← pow_add]
  rcases le_total t 1 with h | h
  · exact (pow_le_pow_of_le_one ht h (mem_Ico.mp hk).1).trans (le_add_of_nonneg_right
      (pow_nonneg ht _))
  exact (pow_le_pow_right₀ h (Nat.le_of_lt_succ (mem_Ico.mp hk).2)).trans
    (le_add_of_nonneg_left (sq_nonneg _))

private theorem kinetic_degree_bound {b : ℝ} (hb : 0 < b)
    (hm : ∀ x : Cell n, Cost.mass (expand n kinetic x) ≤ b)
    (d : ℝ) (k : ℕ) (hk : k ∈ Ico 2 11) :
    ‖Finite.embed ((d : ℂ)^k • ∑ x : Cell n,
      (FlatPair.degree (diagStep n) k (expand n kinetic x)).wick (Fock n) 1)‖ ≤
      energyConst 2 k * (2^10 * b) *
        (Real.sqrt (count n) * (d^2 * count n * (1 + (d^2 * count n)^4))) := by
  have hc := count_pos n
  have he := energyConst_pos 2 k
  have h := block_sum_local (k := k) (b := 2^10 * b)
    (lt_of_lt_of_le (by decide : 0 < 2) (mem_Ico.mp hk).1)
    (fun x : Cell n => FlatPair.degree (diagStep n) k (expand n kinetic x))
    (fun x => (degree_mass (on_degree (Cost.kinetic_degree x)) (diagStep n) flat_bound k).trans
      (mul_le_mul_of_nonneg_left (hm x) (by positivity)))
    (fun _ => degree_length _ _ _) (fun x => degree_local (Cost.kinetic_local x) _ _)
  have hp := power_bound (|d| * Real.sqrt (count n)) (by positivity) k hk
  rw [mul_pow _ _ 2, sq_abs, Real.sq_sqrt hc.le, mul_pow] at hp
  rw [map_smul, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)) (by positivity))
  exact le_of_eq (by ring)

theorem kinetic_upper : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (d r : ℝ),
    ‖Finite.embed ((r:ℂ)^2 • value n d kinetic)‖ ≤
      C * (kineticCost n d r * (1 + (d^2 * count n)^4)) := by
  obtain ⟨b, hb, hm⟩ := Cost.mass_bounds
  let C := ∑ k ∈ Ico 2 11, energyConst 2 k * (2^10 * b)
  have hC : 0 < C := sum_pos (fun k _ => mul_pos (energyConst_pos 2 k) (by positivity))
    ⟨2, by decide⟩
  refine ⟨C, hC, fun n d r => ?_⟩
  have hc := count_pos n
  have hl (x : Cell n) := on_degree (Cost.kinetic_degree x)
  rw [map_smul, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, value, grid,
    Block.wick_scale, Block.wick_collect, sum_displaced_tail _ _ _ hl (kinetic_zero n) kinetic_linear,
    LinearMap.smul_apply, Complex.ofReal_inv, map_smul, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hc]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum]
  have h := norm_sum_le_of_le (Ico 2 11) (fun k hk =>
    kinetic_degree_bound hb (fun x : Cell n => (hm n x).1) d k hk)
  rw [← Finset.sum_mul] at h
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le))
    (sq_nonneg r)).trans_eq ?_
  change r^2 * ((count n)⁻¹ * (C * (Real.sqrt (count n) *
    (d^2 * count n * (1 + (d^2 * count n)^4))))) = _
  unfold kineticCost
  field_simp

#print axioms kinetic_upper

end ADM.Split.Squeeze
