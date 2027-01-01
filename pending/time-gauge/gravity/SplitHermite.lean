import SplitHermiteEnergy

/-! # Unbounded normalized squared Hermite evaluations at every complex point -/
noncomputable section
namespace ADM.Split.Hermite
open Finset
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def mass (z : ℂ) (V : ℝ) (k : ℕ) : ℝ := ‖P z V k‖^2 / weight V k

theorem mass_nonneg (z : ℂ) {V : ℝ} (hV : 0 < V) (k : ℕ) : 0 ≤ mass z V k :=
  div_nonneg (sq_nonneg _) (weight_pos hV k).le

theorem pair_lower (z : ℂ) {V : ℝ} (hV : 0 < V) (k : ℕ) :
    V ≤ ((k:ℝ)+1) * (2*V + ‖z‖^2) * (mass z V k + mass z V (k+1)) := by
  have hw := weight_pos hV k
  have hz := sq_nonneg ‖z‖
  have h₀ : ((k:ℝ)+1)*V + ‖z‖^2 ≤ ((k:ℝ)+1) * (2*V + ‖z‖^2) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hz]
  have h₁ : 2 * (((k:ℝ)+1)*V) ≤ ((k:ℝ)+1) * (2*V + ‖z‖^2) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hz]
  calc
    _ ≤ ((((k:ℝ)+1)*V + ‖z‖^2) * ‖P z V k‖^2 + 2 * ‖P z V (k+1)‖^2) / weight V k :=
      (le_div_iff₀ hw).mpr ((energy_lower z hV k).2.trans (energy_upper _ _ _ _))
    _ = (((k:ℝ)+1)*V + ‖z‖^2) * mass z V k + 2 * (((k:ℝ)+1)*V) * mass z V (k+1) := by
      unfold mass
      rw [weight_succ]
      field_simp
    _ ≤ _ := by
      rw [mul_add (((k:ℝ)+1) * (2*V + ‖z‖^2))]
      exact add_le_add (mul_le_mul_of_nonneg_right h₀ (mass_nonneg z hV _))
        (mul_le_mul_of_nonneg_right h₁ (mass_nonneg z hV _))

private theorem block_lower {a : ℕ → ℝ} {V R : ℝ} (hR : 0 ≤ R) (ha : ∀ k, 0 ≤ a k)
    (hp : ∀ k : ℕ, V ≤ ((k:ℝ)+1) * R * a k) {m : ℕ} (hm : 0 < m) :
    V ≤ 2 * R * ∑ j ∈ range m, a (m+j) := by
  apply (mul_le_mul_iff_right₀ (show 0 < (m:ℝ) by positivity)).mp
  calc
    _ = ∑ _j ∈ range m, V := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ ∑ j ∈ range m, (2*(m:ℝ)) * R * a (m+j) := by
      apply sum_le_sum
      intro j hj
      have h : ((m+j:ℕ):ℝ)+1 ≤ 2*(m:ℝ) := by
        exact_mod_cast (show m+j+1 ≤ 2*m by have := mem_range.mp hj; omega)
      exact (hp (m+j)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h hR) (ha _))
    _ = _ := by rw [←Finset.mul_sum]; ring

private theorem dyadic_lower {a : ℕ → ℝ} {V R : ℝ} (hR : 0 ≤ R) (ha : ∀ k, 0 ≤ a k)
    (hp : ∀ k : ℕ, V ≤ ((k:ℝ)+1) * R * a k) (t : ℕ) :
    (t:ℝ) * V ≤ 2 * R * ∑ k ∈ range (2^t), a k := by
  induction t with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => ha _)
  | succ t ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ,mul_two,sum_range_add,mul_add]
    exact add_le_add ih (block_lower hR ha hp (by positivity))

/-- Each doubling of the cutoff adds a fixed positive lower bound to the
sum of consecutive pairs. Each individual term is counted at most twice. -/
theorem growth (z : ℂ) {V : ℝ} (hV : 0 < V) (t : ℕ) :
    (t:ℝ) * V ≤ 4 * (2*V + ‖z‖^2) * ∑ k ∈ range (2^t+1), mass z V k := by
  have ha := mass_nonneg z hV
  have hh := dyadic_lower (a := fun k => mass z V k + mass z V (k+1))
    (by positivity : 0 ≤ 2*V + ‖z‖^2) (fun k => add_nonneg (ha k) (ha _)) (pair_lower z hV) t
  have h₀ : (∑ k ∈ range (2^t), mass z V k) ≤ ∑ k ∈ range (2^t+1), mass z V k := by
    rw [sum_range_succ (mass z V) (2^t)]
    exact le_add_of_nonneg_right (ha _)
  have h₁ : (∑ k ∈ range (2^t), mass z V (k+1)) ≤ ∑ k ∈ range (2^t+1), mass z V k := by
    rw [sum_range_succ' (mass z V) (2^t)]
    exact le_add_of_nonneg_right (ha _)
  rw [sum_add_distrib] at hh
  apply hh.trans
  refine (mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) (by positivity)).trans_eq ?_
  ring

theorem unbounded (z : ℂ) {V : ℝ} (hV : 0 < V) (C : ℝ) :
    ∃ m : ℕ, C < ∑ k ∈ range m, ‖P z V k‖^2 / ((k.factorial : ℝ) * V^k) := by
  obtain ⟨t,ht⟩ := exists_nat_gt (4 * (2*V + ‖z‖^2) * C / V)
  refine ⟨2^t+1,?_⟩
  exact (mul_lt_mul_iff_right₀ (show 0 < 4 * (2*V + ‖z‖^2) by positivity)).mp
    (((div_lt_iff₀ hV).mp ht).trans_le (growth z hV t))

#print axioms mass_nonneg
#print axioms pair_lower
#print axioms growth
#print axioms unbounded
end ADM.Split.Hermite
