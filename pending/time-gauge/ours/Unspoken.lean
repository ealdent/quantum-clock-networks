import Assorted
import Dicke

/- **An example for `Assorted.emerges`.** `N` clocks with two levels each, `n` of them in the upper level, all sets of `n` clocks with the same amplitude. Every hand has a zero point `c i` of its own that nobody says. -/
namespace Unspoken
open scoped InnerProductSpace ComplexConjugate
open Accord Instants OneTime Dicke Assorted ContinuousLinearMap

variable {N : ℕ}

theorem real_inner (x y : ℝ) : (⟪(x : ℂ), (y : ℂ)⟫_ℂ).re = x * y := by
  simp [mul_comm]

/-- Every two clocks agree a little in this state. -/
theorem pair {n : ℕ} (h1 : 1 ≤ n) (h2 : n < N) (i j : Fin N) : 0 < (⟪low i (together N n), low j (together N n)⟫_ℂ).re := by
  have p : (0 : ℝ) < (√(N.choose n))⁻¹ := by
    have : (0 : ℝ) < N.choose n := by exact_mod_cast Nat.choose_pos h2.le
    positivity
  set r : ℝ := (√(N.choose n))⁻¹ with hr
  let f : Fin N → Finset (Fin N) → ℝ := fun i s => if i ∈ s then 0 else if (insert i s).card = n then r else 0
  have e : ∀ (i : Fin N) (s : Finset (Fin N)), low i (together N n) s = ((f i s : ℝ) : ℂ) := fun i s => by
    rw [low_apply, together_apply]
    simp only [f]
    split_ifs <;> simp [hr]
  have f0 : ∀ i s, 0 ≤ f i s := fun i s => by
    simp only [f]
    split_ifs <;> first | exact le_rfl | exact p.le
  obtain ⟨u, hu, cu⟩ : ∃ u : Finset (Fin N), u ⊆ (Finset.univ \ {i, j}) ∧ u.card = n - 1 := by
    apply Finset.exists_subset_card_eq
    have : ((Finset.univ : Finset (Fin N)) \ {i, j}).card ≥ N - 2 := by
      have := Finset.le_card_sdiff ({i, j} : Finset (Fin N)) Finset.univ
      have c2 : ({i, j} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    omega
  have iu : i ∉ u := fun m => by simpa using hu m
  have ju : j ∉ u := fun m => by simpa using hu m
  have fu : ∀ k, k ∉ u → f k u = r := fun k hk => by
    simp only [f]
    rw [if_neg hk, if_pos (by rw [Finset.card_insert_of_notMem hk]; omega)]
  rw [PiLp.inner_apply, Complex.re_sum]
  calc 0 < f i u * f j u := by rw [fu i iu, fu j ju]; positivity
    _ ≤ ∑ s, f i s * f j s := Finset.single_le_sum (f := fun s => f i s * f j s) (fun s _ => mul_nonneg (f0 i s) (f0 j s)) (Finset.mem_univ u)
    _ = _ := Finset.sum_congr rfl fun s _ => by rw [e, e, real_inner]

/-- **All premises of `Assorted.emerges` hold together in an example**, and the state is a sum of `K` moments. There are `2 n ≥ 4 K` clocks, `n` of them in the upper level. The hand of clock `i` is `c i • low i` with a zero point `c i` of length one that is not given to the observer in any way: he uses `conj (c i)` because this is what makes the pairs agree. -/
theorem time {n : ℕ} (hn : 0 < n) {ω : ℝ} (hω : ω ≠ 0) {K : ℕ} (hK : K ≠ 0) (h : 4 * K ≤ 2 * n) (c : Fin (2 * n) → ℂ) (hc : ∀ i, ‖c i‖ = 1) (i₀ : Fin (2 * n)) :
    (∀ i, ((fun _ => 1 : Fin (2 * n) → ℕ) i : ℝ) * ω = ((1 : ℕ) : ℝ) * ω) ∧
    Orthonormal ℂ (fun k : Fin K => moment (fun i => conj (c i) • (c i • low i) ^ 1) (together (2 * n) n) K (2 * Real.pi * (k : ℕ) / K)) ∧
      together (2 * n) n = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, moment (fun i => conj (c i) • (c i • low i) ^ 1) (together (2 * n) n) K (2 * Real.pi * (k : ℕ) / K) := by
  have t := timeless (N := 2 * n) (n := n) (by omega) hω
  have c0 : ∀ i, c i ≠ 0 := fun i z => by have := hc i; rw [z, norm_zero] at this; exact zero_ne_one this
  have cc : ∀ i, conj (c i) * c i = 1 := fun i => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
  have small : ∀ i, ‖c i • low (N := 2 * n) i‖ ≤ 1 := fun i => by rw [norm_smul, hc, one_mul]; exact low_small i
  have sep : Separate fun i => c i • low (N := 2 * n) i := by
    simpa using separate_pow (separate (N := 2 * n)) (fun _ => 1) c
  have rate : ∀ i, Rate (go (N := 2 * n) ω) (c i • low i) ((fun _ => ω) i) := fun i => Rate.smul (fun s v => t.ticks s i v) (c i)
  have agree : ∀ i, ⟪((c i₀ • low i₀) ^ ((fun _ => 1 : Fin (2 * n) → ℕ) i₀)) (together (2 * n) n), ((c i • low i) ^ ((fun _ => 1 : Fin (2 * n) → ℕ) i)) (together (2 * n) n)⟫_ℂ ≠ 0 := fun i => by
    have := pair (N := 2 * n) (n := n) (by omega) (by omega) i₀ i
    simp only [pow_one, ContinuousLinearMap.smul_apply, inner_smul_left, inner_smul_right]
    refine mul_ne_zero (c0 i) (mul_ne_zero ((map_ne_zero _).mpr (c0 i₀)) fun z => ?_)
    rw [z] at this
    simp at this
  have b : (fun i => conj (c i) • (c i • low (N := 2 * n) i) ^ ((fun _ => 1 : Fin (2 * n) → ℕ) i)) = low := by
    funext i
    rw [pow_one, smul_smul, cc, one_smul]
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have k : (4 * K : ℝ) ≤ 2 * n := by exact_mod_cast h
  have r := (Assorted.emerges t.one t.rest small sep rate (fun _ => 1) (fun i => conj (c i)) (fun i => by rw [RCLike.norm_conj, hc]) i₀ (by simpa using hω) agree).1
  have := Assorted.moments t.one t.rest small sep rate (fun _ => 1) (fun i => conj (c i)) (fun i => by rw [RCLike.norm_conj, hc]) i₀ (by simpa using hω) agree hK (by
    rw [b, Dicke.agree (by omega) (by omega), Fintype.card_fin]
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith)
  exact ⟨r, this.1, this.2.1⟩

/-- All amplitudes are numbers that are not negative. -/
def Pos (x : Pairs N) : Prop := ∀ s, ∃ y : ℝ, 0 ≤ y ∧ x s = (y : ℂ)

theorem pos_together (n : ℕ) : Pos (together N n) := fun s => by
  rw [together_apply]
  split_ifs
  · exact ⟨_, by positivity, rfl⟩
  · exact ⟨0, le_rfl, by simp⟩

theorem pos_low {x : Pairs N} (h : Pos x) (i : Fin N) : Pos (low i x) := fun s => by
  rw [low_apply]
  split_ifs
  · exact ⟨0, le_rfl, by simp⟩
  · exact h _

theorem pos_add {x y : Pairs N} (h : Pos x) (k : Pos y) : Pos (x + y) := fun s => by
  obtain ⟨a, a0, ha⟩ := h s
  obtain ⟨b, b0, hb⟩ := k s
  exact ⟨a + b, add_nonneg a0 b0, by rw [PiLp.add_apply, ha, hb]; push_cast; rfl⟩

theorem pos_half {x : Pairs N} (h : Pos x) : Pos ((2⁻¹ : ℂ) • x) := fun s => by
  obtain ⟨a, a0, ha⟩ := h s
  exact ⟨2⁻¹ * a, by positivity, by rw [PiLp.smul_apply, ha, smul_eq_mul]; push_cast; rfl⟩

theorem pos_inner {x y : Pairs N} (h : Pos x) (k : Pos y) (u : Finset (Fin N)) : (⟪x u, y u⟫_ℂ).re ≤ (⟪x, y⟫_ℂ).re := by
  rw [PiLp.inner_apply, Complex.re_sum]
  refine Finset.single_le_sum (f := fun s => (⟪x s, y s⟫_ℂ).re) (fun s _ => ?_) (Finset.mem_univ u)
  obtain ⟨a, a0, ha⟩ := h s
  obtain ⟨b, b0, hb⟩ := k s
  show 0 ≤ (⟪x s, y s⟫_ℂ).re
  rw [ha, hb, real_inner]
  exact mul_nonneg a0 b0

/-- The hand of a slow clock that is made of the first two systems. It takes one quantum away. -/
noncomputable def slow : Pairs 4 →L[ℂ] Pairs 4 := (2⁻¹ : ℂ) • (low 0 + low 1)

/-- The hand of a fast clock that is made of the other two systems. It takes two quanta away. -/
noncomputable def fast : Pairs 4 →L[ℂ] Pairs 4 := low 2 * low 3

/-- **Two clocks of different kinds that agree.** Four systems with two levels, two of them in the upper level. The hand `slow` turns at the rate `ω` and the hand `fast` at the rate `2 ω`. Two steps of the slow hand agree with one step of the fast hand. So the premises of `Assorted.comes_out` hold with `m = 2`, `n = 1` and rates that differ. -/
theorem ratio {ω : ℝ} (hω : ω ≠ 0) : ‖together 4 2‖ = 1 ∧ (∀ t, ∃ p : ℂ, go (N := 4) ω t (together 4 2) = p • together 4 2) ∧
    ‖slow‖ ≤ 1 ∧ ‖fast‖ ≤ 1 ∧ Rate (go (N := 4) ω) slow ω ∧ Rate (go (N := 4) ω) fast (2 * ω) ∧ ω ≠ 2 * ω ∧ ⟪(slow ^ 2) (together 4 2), (fast ^ 1) (together 4 2)⟫_ℂ ≠ 0 := by
  have t := timeless (N := 4) (n := 2) (by omega) hω
  have rl : ∀ i, Rate (go (N := 4) ω) (low i) ω := fun i s v => t.ticks s i v
  refine ⟨t.one, t.rest, ?_, ?_, ((rl 0).add (rl 1)).smul _, ?_, fun e => hω (by linarith), fun z => ?_⟩
  · rw [slow, norm_smul]
    have := (norm_add_le (low (N := 4) 0) (low 1)).trans (add_le_add (low_small 0) (low_small 1))
    have h2 : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by simp
    rw [h2]
    linarith
  · exact (norm_mul_le _ _).trans (mul_le_one₀ (low_small 2) (norm_nonneg _) (low_small 3))
  · have := (rl 2).mul (rl 3)
    rwa [← two_mul] at this
  · have P := pos_together (N := 4) 2
    have x : Pos ((slow ^ 2) (together 4 2)) := by
      have step : ∀ y : Pairs 4, Pos y → Pos (slow y) := fun y hy => pos_half (pos_add (pos_low hy 0) (pos_low hy 1))
      rw [pow_two]
      exact step _ (step _ P)
    have y : Pos ((fast ^ 1) (together 4 2)) := by
      rw [pow_one]
      exact pos_low (pos_low P 3) 2
    have := pos_inner x y ∅
    rw [z] at this
    have r : (0 : ℝ) < (√((Nat.choose 4 2 : ℕ) : ℝ))⁻¹ := by
      have : (0 : ℝ) < (Nat.choose 4 2 : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
      positivity
    have c1 : ({1, 0} : Finset (Fin 4)).card = 2 := by decide
    have c2 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    have vx : (slow ^ 2) (together 4 2) ∅ = ((2⁻¹ * (√((Nat.choose 4 2 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
      simp [slow, pow_two, low_apply, together_apply, c1, c2]
      ring
    have vy : (fast ^ 1) (together 4 2) ∅ = (((√((Nat.choose 4 2 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
      simp [fast, low_apply, together_apply]
    rw [vx, vy, real_inner] at this
    simp only [Complex.zero_re] at this
    nlinarith

#print axioms real_inner
#print axioms pair
#print axioms time
#print axioms pos_together
#print axioms pos_low
#print axioms pos_add
#print axioms pos_half
#print axioms pos_inner
#print axioms ratio
end Unspoken
