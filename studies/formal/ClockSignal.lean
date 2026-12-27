import Formal.ClockTally

/-!
Exact, unconditioned response at any distinct site. Blanks, token
locations and paths on the other arm are all included in the denominator.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Circle
open Token

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable {i j : ZMod n}

/-- Probability of a one in the target output register, without
selecting a particle position, activity count, orientation or success. -/
def signal (i j : ZMod n) (b : Bool) : ℝ :=
  Token.chance (relay (graph n) i b) (outputs j)

theorem signal_count (e : i ≠ j) (b : Bool) :
    signal i j b = if b = true then
      (((n+1-pos i j).choose 3 + (n+1-pos j i).choose 3 : ℕ) : ℝ) / casesCount n else 0 := by
  let f := relay (graph n) i b
  let hit (z : Pattern (graph n)) : ℕ :=
    if outputs j (answer (track n) f z).val then 1 else 0
  have eval (t : ZMod n) (g : Gap n) :
      hit (choose t (some g)) = if b = true ∧ (direct t g i j ∨ reverse t g i j) then 1 else 0 := by
    unfold hit f; rw [answered e]; split_ifs <;> rfl
  have miss (t : ZMod n) : hit (choose t none) = 0 := if_neg (answered_blank t i j b)
  have sum : (∑ z, hit z) =
      if b = true then (n+1-pos i j).choose 3 + (n+1-pos j i).choose 3 else 0 := by
    rw [← Equiv.sum_comp (pictures n) hit,Fintype.sum_prod_type]
    change (∑ t, ∑ g : Option (Gap n), hit (choose t g)) = _
    simp only [Fintype.sum_option,miss,zero_add,eval]
    by_cases k : b = true
    · simp only [k,true_and,if_true]; exact arrivals e
    simp [k]
  rw [signal,Token.sample (track n),pattern_count]
  change ((∑ z, hit z : ℕ) : ℝ) / casesCount n = _
  rw [sum]; split <;> simp

theorem dark_signal (e : i ≠ j) : signal i j false = 0 := by simp [signal_count e]

omit [NeZero n] [Fact (2 < n)] in
section
theorem choose_two (m : ℕ) : 2 * (m.choose 2 : ℝ) = m * ((m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show k.succ.choose 2 = k.choose 1 + k.choose 2 from Nat.choose_succ_succ _ 1]
    push_cast; rw [Nat.choose_one_right]; linarith

theorem choose_three (m : ℕ) :
    6 * ((m+1).choose 3 : ℝ) = (m:ℝ)^3 - m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show (k.succ+1).choose 3 = (k+1).choose 2 + (k+1).choose 3 from Nat.choose_succ_succ _ 2]
    have h := choose_two (k+1)
    push_cast at h ⊢; linarith

theorem cases_real (n : ℕ) :
    2 * (casesCount n : ℝ) = n * ((n:ℝ)^2 - n + 2) := by
  rw [casesCount,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  linarith [congrArg (fun t => (n:ℝ)*t) (choose_two n)]

def fraction (n d : ℕ) : ℝ :=
  ((n:ℝ)^2 - 3*d*((n:ℝ)-d) - 1) / (3*((n:ℝ)^2 - n + 2))

theorem denom_pos (x : ℝ) : 0 < x^2 - x + 2 := by nlinarith [sq_nonneg (x-1/2)]

theorem fraction_ge (n d : ℕ) (large : 2 < n) (a : 0 < d) (b : d < n) :
    1/14 ≤ fraction n d := by
  by_cases p : n = 3
  · subst n
    rcases (show d = 1 ∨ d = 2 by omega) with rfl|rfl <;> norm_num [fraction]
  have h : 4 ≤ (n:ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
  rw [fraction,div_le_div_iff₀ (by norm_num) (mul_pos (by norm_num) (denom_pos n))]
  nlinarith [sq_nonneg ((n:ℝ) - 2*d)]

end

theorem signal_formula (e : i ≠ j) : signal i j true = fraction n (pos i j) := by
  have add := pos_rev e
  have nonzero : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have count : (0:ℝ) < casesCount n := by
    have p := mul_pos nonzero (denom_pos n)
    rw [← cases_real] at p; linarith
  have h : (pos i j:ℝ) + pos j i = n := by exact_mod_cast add
  have eq1 : n+1-pos i j = pos j i+1 := by omega
  have eq2 : n+1-pos j i = pos i j+1 := by omega
  rw [signal_count e,if_pos rfl,eq1,eq2,Nat.cast_add,fraction,
    div_eq_div_iff count.ne' (mul_pos (by norm_num) (denom_pos n)).ne']
  have l := choose_three (pos j i)
  have r := choose_three (pos i j)
  have q := cases_real n
  rw [show (pos j i:ℝ) = n - (pos i j:ℝ) by linarith] at l
  linear_combination
    (((n:ℝ)^2 - n + 2) / 2) * (l+r) -
    (((n:ℝ)^2 - 3*pos i j*((n:ℝ)-pos i j) - 1) / 2) * q

theorem persistent_signal (e : i ≠ j) :
    1/14 ≤ signal i j true - signal i j false := by
  rw [signal_formula e,dark_signal e,sub_zero]
  exact fraction_ge _ _ Fact.out (pos_positive e) (pos_lt i j)

end ClockNetwork.Circle
