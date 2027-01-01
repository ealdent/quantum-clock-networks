import Powers
import Rowsum

/- **Asking all waves for amplitude and phase at once.** There are finitely many waves, and `n` says how many quanta are in each. The coherent state with the amplitudes `z` contains the pattern `n` with the amplitude `conj (amp n z)`. So `amp n z` is what the pattern `n` contributes if one asks for this coherent state. These functions have the mean square one and are apart (`amp_apart`).

If one takes one quantum out of the wave `k` before asking, this gives `down k n z`. It is nearly `z k * amp n z`, as for a classical wave with the amplitude `z k`. What is left over is `left k n z`. **The left-over functions are apart too**, each with the mean square one, for all waves and all patterns together (`left_apart`). So the left-overs of different waves do not add up in step. -/
namespace Askall
open MeasureTheory Filter Topology Fading Portrait Powers Rowsum
open scoped ComplexConjugate Nat

variable {κ : Type*} [Fintype κ]

/-- What the pattern `n` contributes if one asks for the coherent state with the amplitudes `z`. -/
noncomputable def amp (n : κ →₀ ℕ) (z : κ → ℂ) : ℂ := ((√(many n))⁻¹ : ℝ) * mon 0 n z * (Real.exp (-square z / 2) : ℂ)

theorem amp_flows (n : κ →₀ ℕ) : Continuous (amp n) := (continuous_const.mul (mon_flows 0 n)).mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (square_flows.neg.div_const 2)))

theorem mon_mul (n m : κ →₀ ℕ) (z : κ → ℂ) : mon n 0 z * mon 0 m z = mon n m z := by simp [mon]

/-- The product of two of these functions. -/
theorem amp_amp (n m : κ →₀ ℕ) (z : κ → ℂ) : conj (amp n z) * amp m z = (((√(many n))⁻¹ * (√(many m))⁻¹ : ℝ) : ℂ) * held n m z := by
  have e : (Real.exp (-square z) : ℂ) = (Real.exp (-square z / 2) : ℂ) * (Real.exp (-square z / 2) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  rw [amp, amp, held, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, mon_conj, e, ← mon_mul n m z]
  push_cast
  ring

/-- The mean of `held` with the right total weight. -/
theorem held_mean (n m : κ →₀ ℕ) [DecidableEq κ] : ∫ z, held n m z ∂(area κ) = if n = m then (many n : ℂ) else 0 := by
  rw [area_sum, means]
  split_ifs with h
  · rw [mul_comm, mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ mass_pos.ne', Complex.ofReal_one, mul_one]
  · rw [mul_zero]

theorem amp_mean [DecidableEq κ] (n m : κ →₀ ℕ) : ∫ z, conj (amp n z) * amp m z ∂(area κ) = if n = m then 1 else 0 := by
  simp only [amp_amp]
  rw [integral_const_mul, held_mean]
  split_ifs with h
  · subst h
    have p : (0 : ℝ) < many n := by exact_mod_cast many_pos n
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt p.le, inv_mul_cancel₀ p.ne', Complex.ofReal_one]
  · rw [mul_zero]

theorem square_mem {f : (κ → ℂ) → ℂ} (cf : Continuous f) (h : Integrable (fun z => conj (f z) * f z) (area κ)) : MemLp f 2 (area κ) := by
  rw [memLp_two_iff_integrable_sq_norm cf.aestronglyMeasurable]
  refine h.norm.congr (Eventually.of_forall fun z => ?_)
  simp only [norm_mul, RCLike.norm_conj]
  ring

theorem amp_mem (n : κ →₀ ℕ) : MemLp (amp n) 2 (area κ) := square_mem (amp_flows n) (by
  simp only [amp_amp]
  exact (area_integrable (held_integrable n n)).const_mul _)

/-- **The functions of different patterns are apart.** -/
theorem amp_apart [DecidableEq κ] : Apart (area κ) (amp (κ := κ)) where
  small := amp_mem
  own n := by rw [amp_mean, if_pos rfl]
  other n m h := by rw [amp_mean, if_neg h]

theorem mon_times (a b c d : κ →₀ ℕ) (z : κ → ℂ) : mon a b z * mon c d z = mon (a + c) (b + d) z := by
  simp only [mon, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

variable [DecidableEq κ]

/-- What the pattern `n` contributes if one quantum is taken out of the wave `k` before asking. -/
noncomputable def down (k : κ) (n : κ →₀ ℕ) (z : κ → ℂ) : ℂ := (√(n k) : ℂ) * amp (n - Finsupp.single k 1) z

/-- The left-over, without the factors that do not matter. -/
noncomputable def low (k : κ) (n : κ →₀ ℕ) (z : κ → ℂ) : ℂ := n k * mon 0 (n - Finsupp.single k 1) z - mon (Finsupp.single k 1) n z

/-- What is left over if `z k * amp n z` is taken away from `down k n z`. -/
noncomputable def left (k : κ) (n : κ →₀ ℕ) (z : κ → ℂ) : ℂ := down k n z - z k * amp n z

theorem root_many {n : κ →₀ ℕ} {k : κ} : √(n k : ℝ) * (√(many (n - Finsupp.single k 1)))⁻¹ = n k * (√(many n))⁻¹ := by
  by_cases h : n k = 0
  · simp [h]
  · have hn := take_one h
    have hm : (many n : ℝ) = n k * many (n - Finsupp.single k 1) := by
      have := many_more (n - Finsupp.single k 1) k
      rw [hn, Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)] at this
      exact_mod_cast this
    have p : (0 : ℝ) < n k := by exact_mod_cast Nat.pos_of_ne_zero h
    have q : (0 : ℝ) < many (n - Finsupp.single k 1) := by exact_mod_cast many_pos _
    rw [hm, Real.sqrt_mul p.le, mul_inv, ← mul_assoc]
    congr 1
    rw [eq_mul_inv_iff_mul_eq₀ (Real.sqrt_pos.mpr p).ne', Real.mul_self_sqrt p.le]

theorem left_low (k : κ) (n : κ →₀ ℕ) (z : κ → ℂ) : left k n z = ((√(many n))⁻¹ : ℝ) * low k n z * (Real.exp (-square z / 2) : ℂ) := by
  have e : (√(n k) : ℂ) * (((√(many (n - Finsupp.single k 1)))⁻¹ : ℝ) : ℂ) = n k * (((√(many n))⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast root_many (n := n) (k := k)
  have m : mon (Finsupp.single k 1) n z = z k * mon 0 n z := by rw [← mon_more, zero_add]
  rw [left, down, amp, amp, low, m]
  linear_combination (mon 0 (n - Finsupp.single k 1) z * (Real.exp (-square z / 2) : ℂ)) * e

theorem low_low (k l : κ) (n m : κ →₀ ℕ) (z : κ → ℂ) : conj (left k n z) * left l m z = (((√(many n))⁻¹ * (√(many m))⁻¹ : ℝ) : ℂ) *
    (n k * m l * held (n - Finsupp.single k 1) (m - Finsupp.single l 1) z - n k * held (n - Finsupp.single k 1 + Finsupp.single l 1) m z - m l * held n (m - Finsupp.single l 1 + Finsupp.single k 1) z + held (n + Finsupp.single l 1) (m + Finsupp.single k 1) z) := by
  have e : (Real.exp (-square z) : ℂ) = (Real.exp (-square z / 2) : ℂ) * (Real.exp (-square z / 2) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  have t1 := mon_times (n - Finsupp.single k 1) 0 0 (m - Finsupp.single l 1) z
  have t2 := mon_times (n - Finsupp.single k 1) 0 (Finsupp.single l 1) m z
  have t3 := mon_times n (Finsupp.single k 1) 0 (m - Finsupp.single l 1) z
  have t4 := mon_times n (Finsupp.single k 1) (Finsupp.single l 1) m z
  rw [add_zero, zero_add] at t1
  rw [zero_add] at t2
  rw [add_zero] at t3
  rw [add_comm (Finsupp.single k 1)] at t3 t4
  rw [left_low, left_low, low, low, held, held, held, held, ← t1, ← t2, ← t3, ← t4, e]
  simp only [map_mul, map_sub, Complex.conj_ofReal, mon_conj, Complex.conj_natCast]
  push_cast
  ring

omit [DecidableEq κ] in
theorem left_flows (k : κ) (n : κ →₀ ℕ) : Continuous (left k n) := ((continuous_const.mul (amp_flows _))).sub ((continuous_apply k).mul (amp_flows n))

omit [DecidableEq κ] in
theorem held_mean_integrable (n m : κ →₀ ℕ) : Integrable (held n m) (area κ) := area_integrable (held_integrable n m)

theorem area_parts (n m : κ →₀ ℕ) (k : κ) : ∫ z, held n (m + Finsupp.single k 1) z ∂(area κ) = n k * ∫ z, held (n - Finsupp.single k 1) m z ∂(area κ) := by
  rw [area_sum, area_sum, parts]
  ring

theorem left_mean (k l : κ) (n m : κ →₀ ℕ) : ∫ z, conj (left k n z) * left l m z ∂(area κ) = if k = l ∧ n = m then 1 else 0 := by
  have i := held_mean_integrable (κ := κ)
  have e : ∫ z, conj (left k n z) * left l m z ∂(area κ) = (((√(many n))⁻¹ * (√(many m))⁻¹ : ℝ) : ℂ) *
      (n k * m l * (∫ z, held (n - Finsupp.single k 1) (m - Finsupp.single l 1) z ∂(area κ)) - n k * (∫ z, held (n - Finsupp.single k 1 + Finsupp.single l 1) m z ∂(area κ)) - m l * (∫ z, held n (m - Finsupp.single l 1 + Finsupp.single k 1) z ∂(area κ)) + ∫ z, held (n + Finsupp.single l 1) (m + Finsupp.single k 1) z ∂(area κ)) := by
    simp only [low_low]
    have a := (i (n - Finsupp.single k 1) (m - Finsupp.single l 1)).const_mul ((n k : ℂ) * m l)
    have b := (i (n - Finsupp.single k 1 + Finsupp.single l 1) m).const_mul (n k : ℂ)
    have c := (i n (m - Finsupp.single l 1 + Finsupp.single k 1)).const_mul (m l : ℂ)
    have s := (integral_add ((a.sub b).sub c) (i (n + Finsupp.single l 1) (m + Finsupp.single k 1))).trans (congrArg (· + _) ((integral_sub (a.sub b) c).trans (congrArg (· - _) (integral_sub a b))))
    simp only [integral_const_mul, Pi.sub_apply] at s
    rw [integral_const_mul]
    exact congrArg _ s
  rw [e, area_parts, area_parts]
  have fact : (n k : ℂ) * (∫ z, held (n - Finsupp.single k 1 + Finsupp.single l 1) m z ∂(area κ)) + (if k = l then ∫ z, held n m z ∂(area κ) else 0) = ((n + Finsupp.single l 1 : κ →₀ ℕ) k : ℂ) * ∫ z, held (n + Finsupp.single l 1 - Finsupp.single k 1) m z ∂(area κ) := by
    by_cases h : k = l
    · subst h
      rw [if_pos rfl, add_tsub_cancel_right, Finsupp.add_apply, Finsupp.single_eq_same]
      by_cases h0 : n k = 0
      · rw [h0]
        push_cast
        ring
      · rw [take_one h0]
        push_cast
        ring
    · rw [if_neg h, add_zero, Finsupp.add_apply, Finsupp.single_eq_of_ne h, add_zero]
      by_cases h0 : n k = 0
      · rw [h0, Nat.cast_zero, zero_mul, zero_mul]
      · rw [tsub_add_eq_add_tsub (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h0))]
  rw [← fact]
  by_cases h : k = l
  · have a := amp_mean n m
    simp only [amp_amp] at a
    rw [integral_const_mul] at a
    simp only [h, true_and, if_true]
    rw [← a]
    ring
  · rw [if_neg h, if_neg fun x => h x.1]
    ring

theorem left_mem (k : κ) (n : κ →₀ ℕ) : MemLp (left k n) 2 (area κ) := square_mem (left_flows k n) (by
  simp only [low_low]
  have i := held_mean_integrable (κ := κ)
  exact ((((i _ _).const_mul _).sub ((i _ _).const_mul _)).sub ((i _ _).const_mul _) |>.add (i _ _)).const_mul _)

/-- **The left-over functions are apart**, for all waves and all patterns together. -/
theorem left_apart : Apart (area κ) (fun i : κ × (κ →₀ ℕ) => left i.1 i.2) where
  small i := left_mem i.1 i.2
  own i := by rw [left_mean, if_pos ⟨rfl, rfl⟩]
  other i j h := by rw [left_mean, if_neg fun x => h (Prod.ext x.1 x.2)]

#print axioms amp_flows
#print axioms mon_mul
#print axioms amp_amp
#print axioms held_mean
#print axioms amp_mean
#print axioms square_mem
#print axioms amp_mem
#print axioms amp_apart
#print axioms mon_times
#print axioms root_many
#print axioms left_low
#print axioms low_low
#print axioms left_flows
#print axioms held_mean_integrable
#print axioms area_parts
#print axioms left_mean
#print axioms left_mem
#print axioms left_apart
end Askall
