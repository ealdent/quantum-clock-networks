import SliceWeylReserve

/-! # Integer extrapolation of all positive powers up to any fixed degree -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Reserve
open Finset
set_option maxHeartbeats 500000

/-- Solve the transpose of the unit triangular Pascal matrix over the integers.
The last unknown is the last target. Subtract its contribution and recurse. -/
def pascal : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, b, i => if i = 0 then b 0 else 0
  | m+1, b, i =>
    if i = m+1 then b (m+1)
    else pascal m (fun k => b k - b (m+1) * ((m+1).choose k : ℤ)) i

theorem pascal_spec (m : ℕ) (b : ℕ → ℤ) (k : ℕ) (hk : k ≤ m) :
    ∑ i ∈ range (m+1), pascal m b i * (i.choose k : ℤ) = b k := by
  induction m generalizing b k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [pascal]
  | succ m ih =>
    rw [sum_range_succ]
    let b' (j : ℕ) := b j - b (m+1) * ((m+1).choose j : ℤ)
    have h : ∑ i ∈ range (m+1), pascal (m+1) b i * (i.choose k : ℤ) =
        ∑ i ∈ range (m+1), pascal m b' i * (i.choose k : ℤ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [pascal,if_neg (mem_range.mp hi).ne]
    rw [h,pascal,if_pos rfl]
    rcases lt_or_eq_of_le hk with hlt|rfl
    · rw [ih b' k (by omega)]
      exact sub_add_cancel _ _
    · rw [sum_eq_zero (fun i hi => by
        rw [Nat.choose_eq_zero_of_lt (mem_range.mp hi),Nat.cast_zero,mul_zero]),
        Nat.choose_self,Nat.cast_one,mul_one,zero_add]

/-- No search over signed multiplicities is required. -/
def weights (m q : ℕ) : ℕ → ℤ :=
  pascal m (fun k => ((q.choose k / 2 : ℕ) : ℤ))

theorem weights_sum (m q : ℕ) : ∑ i ∈ range (m+1), weights m q i = 0 := by
  simpa [weights] using pascal_spec m (fun k => ((q.choose k / 2 : ℕ) : ℤ)) 0 (Nat.zero_le _)

private theorem choose_even {q k : ℕ} (hk : 1 ≤ k) (hq : k*2 ∣ q) :
    2 ∣ q.choose k := by
  cases k with
  | zero => omega
  | succ k =>
    cases q with
    | zero => simp
    | succ q =>
      apply Nat.dvd_of_mul_dvd_mul_left (Nat.succ_pos k)
      rw [mul_comm (k+1) ((q+1).choose (k+1)),← Nat.succ_mul_choose_eq]
      exact dvd_mul_of_dvd_left hq _

theorem weights_choose {m q : ℕ} (hq : ∀ k : ℕ, 1 ≤ k → k ≤ m → k*2 ∣ q)
    (k : ℕ) (hk : 1 ≤ k) (hm : k ≤ m) :
    ∑ i ∈ range (m+1), 2 * weights m q i * (i.choose k : ℤ) = (q.choose k : ℤ) := by
  simp only [mul_assoc,← mul_sum,weights]
  rw [pascal_spec m _ k hm]
  exact_mod_cast Nat.mul_div_cancel' (choose_even hk (hq k hk hm))

private theorem step (i k : ℕ) :
    (i : ℤ) * (i.choose k : ℤ) =
      (k : ℤ) * (i.choose k : ℤ) + ((k+1 : ℕ) : ℤ) * (i.choose (k+1) : ℤ) := by
  rcases lt_or_ge i k with h|h
  · rw [Nat.choose_eq_zero_of_lt h,Nat.choose_eq_zero_of_lt (show i < k+1 by omega)]
    simp
  have he := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq i k)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h] at he
  linear_combination -he

private theorem mixed {m q : ℕ} (hq : ∀ k : ℕ, 1 ≤ k → k ≤ m → k*2 ∣ q)
    (n k : ℕ) (hn : 1 ≤ n+k) (hm : n+k ≤ m) :
    ∑ i ∈ range (m+1), 2 * weights m q i * (i:ℤ)^n * (i.choose k:ℤ) =
      (q:ℤ)^n * (q.choose k:ℤ) := by
  induction n generalizing k with
  | zero =>
    simpa only [pow_zero,one_mul,mul_one] using weights_choose hq k (by omega) (by omega)
  | succ n ih =>
    have hlin :
        ∑ i ∈ range (m+1), 2 * weights m q i * (i:ℤ)^(n+1) * (i.choose k:ℤ) =
        (k:ℤ) * (∑ i ∈ range (m+1), 2 * weights m q i * (i:ℤ)^n * (i.choose k:ℤ)) +
        ((k+1:ℕ):ℤ) * (∑ i ∈ range (m+1), 2 * weights m q i * (i:ℤ)^n *
          (i.choose (k+1):ℤ)) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [pow_succ]
      linear_combination (2 * weights m q i * (i:ℤ)^n) * step i k
    rw [hlin,ih (k+1) (by omega) (by omega),pow_succ]
    have he : (k:ℤ) * (∑ i ∈ range (m+1), 2 * weights m q i * (i:ℤ)^n * (i.choose k:ℤ)) =
        (k:ℤ) * ((q:ℤ)^n * (q.choose k:ℤ)) := by
      by_cases hk : k = 0
      · simp [hk]
      rw [ih k (by omega) (by omega)]
    rw [he]
    linear_combination -((q:ℤ)^n) * step q k

theorem weights_power {m q : ℕ} (hq : ∀ k : ℕ, 1 ≤ k → k ≤ m → k*2 ∣ q)
    (n : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) :
    ∑ i ∈ range (m+1), 2 * (weights m q i : ℝ) * (i:ℝ)^n = (q:ℝ)^n := by
  have he := mixed hq n 0 (by omega) (by omega)
  simp only [Nat.choose_zero_right,Nat.cast_one,mul_one] at he
  exact_mod_cast he

def spacing (m : ℕ) := 2 * (m+1).factorial

theorem spacing_gt (m : ℕ) : m < spacing m := by
  unfold spacing
  have := Nat.self_le_factorial (m+1)
  omega

theorem spacing_dvd {m i : ℕ} (hi : 1 ≤ i) (hm : i ≤ m) : i * 2 ∣ spacing m := by
  rw [mul_comm,spacing]
  exact Nat.mul_dvd_mul_left 2 (Nat.dvd_factorial hi (by omega))

theorem spacing_power (m n : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) :
    ∑ i ∈ range (m+1), 2 * (weights m (spacing m) i : ℝ) * (i:ℝ)^n = (spacing m:ℝ)^n :=
  weights_power (fun _ hi hj => spacing_dvd hi hj) n hn hm

/-- The form used for nonzero transverse tilts. The missing zeroth sample
contributes nothing to a positive power. -/
theorem spacing_normalized (m n : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) :
    ∑ i ∈ range m, 2 * (weights m (spacing m) (i+1) : ℝ) *
      (((i+1:ℕ):ℝ) / (spacing m:ℝ))^n = 1 := by
  have hs := spacing_power m n hn hm
  rw [sum_range_succ',Nat.cast_zero,zero_pow (by omega : n ≠ 0),mul_zero,add_zero] at hs
  have hq : (spacing m:ℝ) ≠ 0 := by
    exact_mod_cast (show spacing m ≠ 0 by have := spacing_gt m; omega)
  simp only [div_pow,← mul_div_assoc,← sum_div]
  rw [hs,div_self (pow_ne_zero n hq)]

theorem extrapolate (m : ℕ) (_hm : 1 ≤ m) :
    ∃ q : ℕ, m < q ∧ (∀ i : ℕ, 1 ≤ i → i ≤ m → i ∣ q) ∧
      ∃ c : ℕ → ℤ, ∀ n : ℕ, 1 ≤ n → n ≤ m →
        ∑ i ∈ range (m+1), 2 * (c i:ℝ) * (i:ℝ)^n = (q:ℝ)^n :=
  ⟨spacing m,spacing_gt m,fun i hi hj => dvd_trans (dvd_mul_right i 2) (spacing_dvd hi hj),
    weights m (spacing m),spacing_power m⟩

#print axioms pascal_spec
#print axioms weights_sum
#print axioms weights_power
#print axioms spacing_power
#print axioms spacing_normalized
#print axioms extrapolate
end ADM.Slice.Tidal.Fock.Reserve
