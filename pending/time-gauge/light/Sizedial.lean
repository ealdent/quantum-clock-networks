import Wavedial
import Anystrength

/- **Marks of the size of a closed universe.** Space is closed and has the same size `a` everywhere. In conformal time the energy of gravity is that of an oscillator with the opposite sign, `- (p ^ 2 + a ^ 2) / 2`, so the size has levels `n = 0, 1, 2, ...`. `size g` is what the size `a` makes of a state `g` that is written in these levels.

`moment N J b` is the mark for the conformal time `b π / J`, counted from the largest size. It is a state of the size on `2 J` neighbouring levels around `N`. The marks exclude each other (`apart`). **In the mark `b` the size is nearly `√(2 N) cos (b π / J)`** (`shows_size`). This is the size of a closed universe with radiation in general relativity: it is zero at the time `- π / 2`, the big bang, and at `π / 2`, the big crunch. -/
namespace Sizedial
open ContinuousLinearMap Nearnumber Wavedial
open Anystrength (root_near)
open OneTime (turn turn_norm turn_add)
open scoped ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The size `a` of the universe, applied to a state that is written in the levels `n`. -/
noncomputable def size (g : ℕ → V) (n : ℕ) : V := (((√2)⁻¹ : ℝ) : ℂ) • ((√(n : ℝ) : ℂ) • g (n - 1) + (√((n : ℝ) + 1) : ℂ) • g (n + 1))

/-- The mark for the conformal time `b π / J`. -/
noncomputable def moment (N : ℝ) (J : ℕ) (b : ℤ) (n : ℕ) : ℂ := if n ∈ block N J then (((√(2 * J))⁻¹ : ℝ) : ℂ) * turn (n * (b * (Real.pi / J))) else 0

/-- The state in which the matter is left if the size shows the mark `b`. Its square is the chance of this answer. -/
noncomputable def seen (N : ℝ) (J : ℕ) (φ : ℕ → V) (b : ℤ) : V := ∑ n ∈ block N J, conj (moment N J b n) • φ n

/-- These are the marks of `Wavedial`, passed in the opposite order, because the energy of the size is negative. -/
theorem moment_mark {J : ℕ} (J0 : J ≠ 0) (N : ℝ) {b : ℤ} {k : ℕ} (same : (k : ℤ) + b = 2 * J) (n : ℕ) : moment N J b n = mark N J k n := by
  unfold moment mark
  split_ifs
  · have j : (J : ℝ) ≠ 0 := by exact_mod_cast J0
    have s : (b : ℝ) = 2 * J - k := by
      have : (k : ℝ) + b = 2 * J := by exact_mod_cast same
      linarith
    have e : (n : ℝ) * (b * (Real.pi / J)) = -(n * (k * (Real.pi / J))) + n * (2 * Real.pi) := by
      rw [s]
      field_simp
      ring
    rw [e, turn_add, turn_round]
    ring
  · rfl

theorem seen_left {J : ℕ} (J0 : J ≠ 0) (N : ℝ) (φ : ℕ → V) {b : ℤ} {k : ℕ} (same : (k : ℤ) + b = 2 * J) : seen N J φ b = left N J φ k :=
  Finset.sum_congr rfl fun n _ => by rw [moment_mark J0 N same]

/-- **The marks exclude each other.** -/
theorem apart {N : ℝ} {J : ℕ} (J0 : J ≠ 0) (le : J ≤ ⌊N⌋₊) {b c : ℤ} (hb : -J < b ∧ b ≤ J) (hc : -J < c ∧ c ≤ J) : ∑ n ∈ block N J, conj (moment N J b n) * moment N J c n = if b = c then 1 else 0 := by
  have pick : ∀ b : ℤ, -J < b ∧ b ≤ J → ∃ k < 2 * J, (∀ n, moment N J b n = mark N J k n) ∧ ((k : ℤ) = 2 * J - b ∨ (k : ℤ) = -b) := fun b hb => by
    by_cases pos : 0 < b
    · refine ⟨(2 * J - b).toNat, by omega, fun n => moment_mark J0 N (by omega) n, Or.inl (by omega)⟩
    · refine ⟨(-b).toNat, by omega, fun n => ?_, Or.inr (by omega)⟩
      rw [← round J0 N]
      exact moment_mark J0 N (by push_cast; omega) n
  obtain ⟨k, hk, ek, ck⟩ := pick b hb
  obtain ⟨m, hm, em, cm⟩ := pick c hc
  rw [Finset.sum_congr rfl fun n _ => by rw [ek n, em n], exclusive J0 le hk hm]
  by_cases same : b = c
  · rw [if_pos same, if_pos (by omega)]
  · rw [if_neg same, if_neg (by omega)]

theorem block_near {N : ℝ} (N0 : 0 ≤ N) {J n : ℕ} (hn : n ∈ block N J) : |(n : ℝ) - N| ≤ J + 1 ∧ |(n : ℝ) + 1 - N| ≤ J + 1 := by
  rw [block, Finset.mem_Ico] at hn
  have a := Nat.floor_le N0
  have b := Nat.lt_floor_add_one N
  have c : (⌊N⌋₊ : ℝ) ≤ n + J := by exact_mod_cast (by omega : ⌊N⌋₊ ≤ n + J)
  have d : (n : ℝ) + 1 ≤ ⌊N⌋₊ + J := by exact_mod_cast hn.2
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- **In the mark `b` the universe has nearly the size `√(2 N) cos (b π / J)`.** The left side is the mean square of the difference, and `2 N` is the square of the largest size. -/
theorem shows_size {N : ℝ} {J : ℕ} (J0 : 0 < J) (le : (J : ℝ) ≤ N) (b : ℤ) (T : Finset ℕ) :
    ∑ n ∈ T, ‖size (moment N J b) n - ((√(2 * N) * Real.cos (b * (Real.pi / J)) : ℝ) : ℂ) • moment N J b n‖ ^ 2 ≤ 2 * N * (2 * (J + 1) ^ 2 / N ^ 2 + 4 / J) := by
  classical
  have j : (0 : ℝ) < J := by exact_mod_cast J0
  have N0 : 0 < N := j.trans_le le
  have fl : J ≤ ⌊N⌋₊ := Nat.le_floor le
  have fN := Nat.floor_le N0.le
  have r0 : 0 < √N := Real.sqrt_pos.mpr N0
  have two : 0 < √2 := Real.sqrt_pos.mpr two_pos
  have ss : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  set θ : ℝ := b * (Real.pi / J) with hθ
  set u : ℝ := (√(2 * J))⁻¹ with hu
  have u0 : 0 < u := by positivity
  have uu : u ^ 2 * (2 * J) = 1 := by rw [hu, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  set g : ℕ → ℂ := fun n => (u : ℂ) * turn (n * θ) with hg
  have m : ∀ n, moment N J b n = if n ∈ block N J then g n else 0 := fun n => rfl
  have gn : ∀ n, ‖g n‖ = u := fun n => by rw [hg]; simp only [norm_mul, turn_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg u0.le]
  set F : Finset ℕ := {⌊N⌋₊ - J, ⌊N⌋₊ + J} with hF
  set F' : Finset ℕ := {⌊N⌋₊ - J - 1, ⌊N⌋₊ + J - 1} with hF'
  have high : ∀ n : ℕ, n ≤ ⌊N⌋₊ + J → √(n : ℝ) ≤ √2 * √N := fun n hn => by
    rw [← Real.sqrt_mul zero_le_two]
    refine Real.sqrt_le_sqrt ?_
    have : (n : ℝ) ≤ ⌊N⌋₊ + J := by exact_mod_cast hn
    linarith
  set I : ℝ := √2 * (J + 1) / √N * u with hI
  have I0 : 0 ≤ I := by positivity
  have point : ∀ n, ‖size (moment N J b) n - ((√(2 * N) * Real.cos θ : ℝ) : ℂ) • moment N J b n‖ ≤ (if n ∈ block N J then I else 0) + ((if n ∈ F then √N * u else 0) + if n ∈ F' then √N * u else 0) := fun n => by
    have e1 : ‖(√(n : ℝ) : ℂ) * moment N J b (n - 1) - (if n ∈ block N J then (√(n : ℝ) : ℂ) * g (n - 1) else 0)‖ ≤ √2 * if n ∈ F then √N * u else 0 := by
      rw [m]
      by_cases same : n - 1 ∈ block N J ↔ n ∈ block N J
      · have z : 0 ≤ √2 * if n ∈ F then √N * u else 0 := by split_ifs <;> positivity
        refine le_trans (le_of_eq ?_) z
        by_cases hn : n ∈ block N J
        · rw [if_pos hn, if_pos (same.mpr hn), sub_self, norm_zero]
        · rw [if_neg hn, if_neg fun h => hn (same.mp h), mul_zero, sub_zero, norm_zero]
      · have hn : n ∈ F := by
          rw [hF, Finset.mem_insert, Finset.mem_singleton]
          rw [block, Finset.mem_Ico, Finset.mem_Ico] at same
          omega
        have hi := high n (by rw [hF, Finset.mem_insert, Finset.mem_singleton] at hn; omega)
        have top : ‖(√(n : ℝ) : ℂ) * g (n - 1)‖ ≤ √2 * (√N * u) := by
          rw [norm_mul, gn, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hi u0.le
        rw [if_pos hn]
        by_cases h1 : n ∈ block N J
        · rw [if_pos h1, if_neg fun h => same ⟨fun _ => h1, fun _ => h⟩, mul_zero, zero_sub, norm_neg]
          exact top
        · rw [if_neg h1, if_pos (by by_contra h; exact same ⟨fun h' => absurd h' h, fun h' => absurd h' h1⟩), sub_zero]
          exact top
    have e2 : ‖(√((n : ℝ) + 1) : ℂ) * moment N J b (n + 1) - (if n ∈ block N J then (√((n : ℝ) + 1) : ℂ) * g (n + 1) else 0)‖ ≤ √2 * if n ∈ F' then √N * u else 0 := by
      rw [m]
      by_cases same : n + 1 ∈ block N J ↔ n ∈ block N J
      · have z : 0 ≤ √2 * if n ∈ F' then √N * u else 0 := by split_ifs <;> positivity
        refine le_trans (le_of_eq ?_) z
        by_cases hn : n ∈ block N J
        · rw [if_pos hn, if_pos (same.mpr hn), sub_self, norm_zero]
        · rw [if_neg hn, if_neg fun h => hn (same.mp h), mul_zero, sub_zero, norm_zero]
      · have hn : n ∈ F' := by
          rw [hF', Finset.mem_insert, Finset.mem_singleton]
          rw [block, Finset.mem_Ico, Finset.mem_Ico] at same
          omega
        have hi := high (n + 1) (by rw [hF', Finset.mem_insert, Finset.mem_singleton] at hn; omega)
        push_cast at hi
        have top : ‖(√((n : ℝ) + 1) : ℂ) * g (n + 1)‖ ≤ √2 * (√N * u) := by
          rw [norm_mul, gn, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hi u0.le
        rw [if_pos hn]
        by_cases h1 : n ∈ block N J
        · rw [if_pos h1, if_neg fun h => same ⟨fun _ => h1, fun _ => h⟩, mul_zero, zero_sub, norm_neg]
          exact top
        · rw [if_neg h1, if_pos (by by_contra h; exact same ⟨fun h' => absurd h' h, fun h' => absurd h' h1⟩), sub_zero]
          exact top
    have e3 : ‖(if n ∈ block N J then (√(n : ℝ) : ℂ) * g (n - 1) else 0) + (if n ∈ block N J then (√((n : ℝ) + 1) : ℂ) * g (n + 1) else 0) - (√2 : ℂ) * (((√(2 * N) * Real.cos θ : ℝ) : ℂ) * if n ∈ block N J then g n else 0)‖ ≤ √2 * if n ∈ block N J then I else 0 := by
      by_cases hn : n ∈ block N J
      swap
      · simp [hn]
      simp only [if_pos hn]
      obtain ⟨n1, n2⟩ := block_near N0.le hn
      have a1 := root_near N0 (Nat.cast_nonneg n) n1
      have a2 := root_near N0 (by positivity : (0 : ℝ) ≤ n + 1) n2
      have c : (√2 : ℂ) * ((√(2 * N) * Real.cos θ : ℝ) : ℂ) = (√N : ℂ) * (turn θ + turn (-θ)) := by
        have t : turn θ + turn (-θ) = ((2 * Real.cos θ : ℝ) : ℂ) := by
          rw [turn, turn]
          push_cast
          rw [Complex.two_cos]
        rw [t, Real.sqrt_mul zero_le_two]
        norm_cast
        linear_combination √N * Real.cos θ * ss
      have back : (√(n : ℝ) : ℂ) * g (n - 1) = (√(n : ℝ) : ℂ) * (turn (-θ) * g n) := by
        rcases n with _ | n
        · simp
        · congr 1
          have s : turn (n * θ) = turn (-θ) * turn ((n + 1 : ℕ) * θ) := by
            rw [← turn_add]
            congr 1
            push_cast
            ring
          change (u : ℂ) * turn (n * θ) = turn (-θ) * ((u : ℂ) * turn ((n + 1 : ℕ) * θ))
          rw [s]
          ring
      have on : g (n + 1) = turn θ * g n := by
        have s : turn ((n + 1 : ℕ) * θ) = turn θ * turn (n * θ) := by
          rw [← turn_add]
          congr 1
          push_cast
          ring
        change (u : ℂ) * turn ((n + 1 : ℕ) * θ) = turn θ * ((u : ℂ) * turn (n * θ))
        rw [s]
        ring
      have whole : (√(n : ℝ) : ℂ) * g (n - 1) + (√((n : ℝ) + 1) : ℂ) * g (n + 1) - (√2 : ℂ) * (((√(2 * N) * Real.cos θ : ℝ) : ℂ) * g n) = ((√(n : ℝ) - √N : ℝ) : ℂ) * (turn (-θ) * g n) + ((√((n : ℝ) + 1) - √N : ℝ) : ℂ) * (turn θ * g n) := by
        rw [back, on, ← mul_assoc (√2 : ℂ), c]
        push_cast
        ring
      rw [whole]
      refine (norm_add_le _ _).trans ?_
      have g1 : ∀ x, ‖turn x * g n‖ = u := fun x => by rw [norm_mul, turn_norm, gn, one_mul]
      rw [norm_mul _ (turn (-θ) * g n), norm_mul _ (turn θ * g n), g1, g1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have b1 := mul_le_mul_of_nonneg_right a1 u0.le
      have b2 := mul_le_mul_of_nonneg_right a2 u0.le
      refine (add_le_add b1 b2).trans (le_of_eq ?_)
      rw [hI]
      linear_combination -((J + 1) / √N * u) * ss
    have inv : (√2)⁻¹ * √2 = 1 := inv_mul_cancel₀ two.ne'
    have invc : (((√2)⁻¹ : ℝ) : ℂ) * (√2 : ℂ) = 1 := by exact_mod_cast inv
    have parts : size (moment N J b) n - ((√(2 * N) * Real.cos θ : ℝ) : ℂ) • moment N J b n = (((√2)⁻¹ : ℝ) : ℂ) * (((if n ∈ block N J then (√(n : ℝ) : ℂ) * g (n - 1) else 0) + (if n ∈ block N J then (√((n : ℝ) + 1) : ℂ) * g (n + 1) else 0) - (√2 : ℂ) * (((√(2 * N) * Real.cos θ : ℝ) : ℂ) * if n ∈ block N J then g n else 0)) + (((√(n : ℝ) : ℂ) * moment N J b (n - 1) - (if n ∈ block N J then (√(n : ℝ) : ℂ) * g (n - 1) else 0)) + ((√((n : ℝ) + 1) : ℂ) * moment N J b (n + 1) - (if n ∈ block N J then (√((n : ℝ) + 1) : ℂ) * g (n + 1) else 0)))) := by
      rw [m n, size]
      simp only [smul_eq_mul]
      linear_combination (((√(2 * N) * Real.cos θ : ℝ) : ℂ) * if n ∈ block N J then g n else 0) * invc
    rw [parts, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ two]
    refine ((norm_add_le _ _).trans (add_le_add e3 ((norm_add_le _ _).trans (add_le_add e1 e2)))).trans (le_of_eq (by ring))
  have cardB : ((block N J).card : ℝ) ≤ 2 * J := by
    have : (block N J).card ≤ 2 * J := by rw [block, Nat.card_Ico]; omega
    exact_mod_cast this
  have cardF : ∀ x y : ℕ, (({x, y} : Finset ℕ).card : ℝ) ≤ 2 := fun x y => by exact_mod_cast Finset.card_le_two
  have only : ∀ (B : Finset ℕ) (c : ℝ), 0 ≤ c → ∑ n ∈ T, (if n ∈ B then c else 0) ≤ B.card * c := fun B c c0 => by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) c0
  have sq : ∀ n, ‖size (moment N J b) n - ((√(2 * N) * Real.cos θ : ℝ) : ℂ) • moment N J b n‖ ^ 2 ≤ 2 * (if n ∈ block N J then I ^ 2 else 0) + (4 * (if n ∈ F then (√N * u) ^ 2 else 0) + 4 * if n ∈ F' then (√N * u) ^ 2 else 0) := fun n => by
    have a := pow_le_pow_left₀ (norm_nonneg _) (point n) 2
    refine a.trans ?_
    have b : ∀ x y z : ℝ, (x + (y + z)) ^ 2 ≤ 2 * x ^ 2 + (4 * y ^ 2 + 4 * z ^ 2) := fun x y z => by nlinarith [sq_nonneg (x - (y + z)), sq_nonneg (y - z)]
    refine (b _ _ _).trans (le_of_eq ?_)
    simp only [ite_pow, zero_pow two_ne_zero]
  refine (Finset.sum_le_sum fun n _ => sq n).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have s1 := (only (block N J) (I ^ 2) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right cardB (sq_nonneg _))
  have s2 := (only F ((√N * u) ^ 2) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right (cardF _ _) (sq_nonneg _))
  have s3 := (only F' ((√N * u) ^ 2) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right (cardF _ _) (sq_nonneg _))
  have q1 : 2 * J * I ^ 2 = 2 * (J + 1) ^ 2 / N := by
    rw [hI, mul_pow, div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt N0.le]
    linear_combination 2 * (J + 1) ^ 2 / N * uu
  have q2 : 2 * (√N * u) ^ 2 = N / J := by
    rw [mul_pow, Real.sq_sqrt N0.le, eq_div_iff j.ne']
    linear_combination N * uu
  have q3 : 2 * N * (2 * (J + 1) ^ 2 / N ^ 2 + 4 / J) = 2 * (2 * (J + 1) ^ 2 / N) + 8 * (N / J) := by field_simp; ring
  rw [q3]
  rw [q1] at s1
  rw [q2] at s2 s3
  linarith

#print axioms moment_mark
#print axioms seen_left
#print axioms apart
#print axioms block_near
#print axioms shows_size
end Sizedial
