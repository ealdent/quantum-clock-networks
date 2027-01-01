import Histories

/- **How sharp a moment is.** The clocks supply `K` steps, and a moment is a sum over these steps. So it does not sit at exactly one reading `x = 1`. It has a small weight at other readings, and here is how much: all readings further away than `r` have together at most the weight `8 / (K r)`. The readings are the values of `x`, numbers of size one on a group of times. -/
namespace Peaked
open scoped InnerProductSpace ComplexConjugate
open Overall Histories

variable {G : Type*} [AddCommGroup G]

/-- An average is not larger than the average of anything larger. -/
theorem overall_dom {f h : G → ℂ} (hf : Limited f) (hh : Limited h) (le : ∀ g, ‖f g‖ ≤ (h g).re) : ‖overall f‖ ≤ (overall h).re := by
  rcases eq_or_ne (overall f) 0 with z | z
  · rw [z, norm_zero]
    exact overall_pos hh fun g => (norm_nonneg _).trans (le g)
  set c : ℂ := conj (overall f) / ‖overall f‖ with hc
  have n0 : (‖overall f‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr z
  have c1 : ‖c‖ = 1 := by
    rw [hc, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr z)]
  have e : c * overall f = ‖overall f‖ := by
    rw [hc, div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, div_eq_iff n0]
    push_cast
    ring
  have lf : Limited fun g => -c * f g := by
    obtain ⟨C, hC⟩ := hf
    exact ⟨C, fun g => by rw [norm_mul, norm_neg, c1, one_mul]; exact hC g⟩
  have p := overall_pos (f := fun g => h g + -c * f g) (by obtain ⟨A, hA⟩ := hh; obtain ⟨B, hB⟩ := lf; exact ⟨A + B, fun g => norm_add_le_of_le (hA g) (hB g)⟩) fun g => by
    have a := (Complex.re_le_norm (c * f g))
    rw [norm_mul, c1, one_mul] at a
    have b := le g
    beta_reduce
    rw [neg_mul, Complex.add_re, Complex.neg_re]
    linarith
  rw [overall_add hh lf, overall_smul _ hf, neg_mul, e, Complex.add_re, Complex.neg_re, Complex.ofReal_re] at p
  linarith

/-- The amplitude of a moment at the reading `x`. -/
noncomputable def kernel (K : ℕ) (x : ℂ) : ℂ := (((√K)⁻¹ : ℝ) : ℂ) * ∑ l ∈ Finset.range K, x ^ l

/-- Away from its own reading a moment is small. -/
theorem kernel_far (K : ℕ) {x : ℂ} (hx : ‖x‖ = 1) : ‖kernel K x‖ * ‖x - 1‖ ≤ 2 / √K := by
  rw [← norm_mul, kernel, mul_assoc, geom_sum_mul, norm_mul, Complex.norm_real, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_inv_mul]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, hx, one_pow, norm_one]
  norm_num

theorem kernel_le (K : ℕ) {x : ℂ} (hx : ‖x‖ = 1) : ‖kernel K x‖ ≤ (√K)⁻¹ * K := by
  rw [kernel, norm_mul, Complex.norm_real, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  gcongr
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow, hx]

/-- What is asked of the readings: they have size one, and no power of them stays the same at all times. -/
structure Reading (x : G → ℂ) : Prop where
  size : ∀ g, ‖x g‖ = 1
  turns : ∀ l : ℕ, l ≠ 0 → ∃ (s : G) (c : ℂ), c ≠ 1 ∧ ∀ g, x (g + s) ^ l = c * x g ^ l

variable {x : G → ℂ}

theorem Reading.power (h : Reading x) (l : ℕ) : overall (fun g => x g ^ l) = if l = 0 then 1 else 0 := by
  split_ifs with e
  · simp only [e, pow_zero, overall_const]
  · obtain ⟨s, c, hc, ht⟩ := h.turns l e
    exact overall_turning ⟨1, fun g => by rw [norm_pow, h.size, one_pow]⟩ hc ht

/-- One over `1 - ρ x`. -/
noncomputable def pole (ρ : ℝ) (x : G → ℂ) (g : G) : ℂ := (1 - ρ * x g)⁻¹

section pole
variable {ρ : ℝ} (h : Reading x) (ρ0 : 0 ≤ ρ) (ρ1 : ρ < 1)
include h ρ0

theorem pole_far (g : G) : 1 - ρ ≤ ‖1 - ρ * x g‖ := by
  have := norm_sub_norm_le (1 : ℂ) (ρ * x g)
  rwa [norm_one, norm_mul, h.size, mul_one, Complex.norm_real, Real.norm_of_nonneg ρ0] at this

include ρ1

theorem pole_ne (g : G) : 1 - ρ * x g ≠ 0 := norm_pos_iff.mp ((sub_pos.mpr ρ1).trans_le (pole_far h ρ0 g))

theorem pole_le (g : G) : ‖pole ρ x g‖ ≤ (1 - ρ)⁻¹ := by
  rw [pole, norm_inv]
  exact inv_anti₀ (sub_pos.mpr ρ1) (pole_far h ρ0 g)

theorem pole_mean : overall (pole ρ x) = 1 := by
  have part : ∀ n : ℕ, overall (fun g => ∑ l ∈ Finset.range (n + 1), (ρ : ℂ) ^ l * x g ^ l) = 1 ∧ Limited fun g => ∑ l ∈ Finset.range (n + 1), (ρ : ℂ) ^ l * x g ^ l := fun n => by
    have lim : ∀ l : ℕ, Limited fun g => (ρ : ℂ) ^ l * x g ^ l := fun l => ⟨ρ ^ l, fun g => by rw [norm_mul, norm_pow, norm_pow, h.size, one_pow, mul_one, Complex.norm_real, Real.norm_of_nonneg ρ0]⟩
    have pw : ∀ l : ℕ, Limited fun g => x g ^ l := fun l => ⟨1, fun g => by rw [norm_pow, h.size, one_pow]⟩
    induction n with
    | zero => simpa [overall_const] using lim 0
    | succ n ih =>
      simp only [Finset.sum_range_succ _ (n + 1)]
      refine ⟨?_, ?_⟩
      · rw [overall_add ih.2 (lim _), ih.1, overall_smul _ (pw _), h.power, if_neg (Nat.succ_ne_zero n), mul_zero, add_zero]
      · obtain ⟨A, hA⟩ := ih.2
        obtain ⟨B, hB⟩ := lim (n + 1)
        exact ⟨A + B, fun g => norm_add_le_of_le (hA g) (hB g)⟩
  have lp : Limited (pole ρ x) := ⟨_, pole_le h ρ0 ρ1⟩
  have close : ∀ n : ℕ, ‖overall (pole ρ x) - 1‖ ≤ ρ ^ (n + 1) * (1 - ρ)⁻¹ := fun n => by
    obtain ⟨p, lim⟩ := part n
    have ln : Limited fun g => (-1 : ℂ) * ∑ l ∈ Finset.range (n + 1), (ρ : ℂ) ^ l * x g ^ l := by
      obtain ⟨A, hA⟩ := lim
      exact ⟨A, fun g => by rw [norm_mul, norm_neg, norm_one, one_mul]; exact hA g⟩
    have e : overall (pole ρ x) - 1 = overall fun g => pole ρ x g + (-1) * ∑ l ∈ Finset.range (n + 1), (ρ : ℂ) ^ l * x g ^ l := by
      rw [overall_add lp ln, overall_smul _ lim, p]
      ring
    rw [e]
    refine overall_le fun g => ?_
    have ne := pole_ne h ρ0 ρ1 g
    have s : ∑ l ∈ Finset.range (n + 1), (ρ : ℂ) ^ l * x g ^ l = (1 - (ρ * x g) ^ (n + 1)) * pole ρ x g := by
      rw [pole, ← div_eq_mul_inv, eq_div_iff ne, ← mul_neg_geom_sum, mul_comm]
      simp only [mul_pow]
    rw [s, show pole ρ x g + -1 * ((1 - (ρ * x g) ^ (n + 1)) * pole ρ x g) = (ρ * x g) ^ (n + 1) * pole ρ x g by ring, norm_mul, norm_pow, norm_mul, h.size, mul_one, Complex.norm_real, Real.norm_of_nonneg ρ0]
    gcongr
    exact pole_le h ρ0 ρ1 g
  have t : Filter.Tendsto (fun n : ℕ => ρ ^ (n + 1) * (1 - ρ)⁻¹) Filter.atTop (nhds (0 * (1 - ρ)⁻¹)) := ((tendsto_pow_atTop_nhds_zero_of_lt_one ρ0 ρ1).comp (Filter.tendsto_add_atTop_nat 1)).mul_const _
  rw [zero_mul] at t
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto' t close))

/-- The average of one over the squared distance to the point `1 / ρ`. -/
theorem pole_square : overall (fun g => ((‖pole ρ x g‖ ^ 2 : ℝ) : ℂ)) = (((1 - ρ ^ 2)⁻¹ : ℝ) : ℂ) := by
  have lp : Limited (pole ρ x) := ⟨_, pole_le h ρ0 ρ1⟩
  have r0 : (1 - ρ ^ 2 : ℝ) ≠ 0 := by nlinarith
  have c0 : ((1 - ρ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast r0
  have e : ∀ g, ((‖pole ρ x g‖ ^ 2 : ℝ) : ℂ) = (((1 - ρ ^ 2)⁻¹ : ℝ) : ℂ) * ((pole ρ x g + conj (pole ρ x g)) + (-1)) := fun g => by
    have ne := pole_ne h ρ0 ρ1 g
    have ne' : 1 - (ρ : ℂ) * conj (x g) ≠ 0 := by
      have := (map_ne_zero (starRingEnd ℂ)).mpr ne
      simpa using this
    have u : x g * conj (x g) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h.size]; simp
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀ c0]
    simp only [pole, map_inv₀, map_sub, map_one, map_mul, Complex.conj_ofReal]
    field_simp
    push_cast
    linear_combination (ρ : ℂ) ^ 2 * u
  have lc : Limited fun g => conj (pole ρ x g) := ⟨_, fun g => by rw [RCLike.norm_conj]; exact pole_le h ρ0 ρ1 g⟩
  have la : Limited fun g => pole ρ x g + conj (pole ρ x g) := ⟨_, fun g => norm_add_le_of_le (pole_le h ρ0 ρ1 g) (by rw [RCLike.norm_conj]; exact pole_le h ρ0 ρ1 g)⟩
  have lo : Limited fun _ : G => (-1 : ℂ) := ⟨1, fun _ => by simp⟩
  have ls : Limited fun g => (pole ρ x g + conj (pole ρ x g)) + (-1) := by
    obtain ⟨A, hA⟩ := la
    exact ⟨A + 1, fun g => norm_add_le_of_le (hA g) (by simp)⟩
  simp only [e]
  rw [overall_smul _ ls, overall_add la lo, overall_add lp lc, overall_conj lp, pole_mean h ρ0 ρ1, overall_const]
  simp

end pole

/-- **A moment is sharp.** Let `b` be any quantity of size at most `c` that is nearly constant near the reading `1`: there it differs from `b₀` by at most `η` wherever `‖x - 1‖ ≤ r`. Then its average with the weights of the moment differs from `b₀` by at most `η + 16 c / (K r)`. -/
theorem sharp (h : Reading x) {K : ℕ} (hK : K ≠ 0) (one : overall (fun g => ((‖kernel K (x g)‖ ^ 2 : ℝ) : ℂ)) = 1) {b : G → ℂ} {b₀ : ℂ} {c η r : ℝ} (r0 : 0 < r) (η0 : 0 ≤ η)
    (small : ∀ g, ‖b g‖ ≤ c) (small₀ : ‖b₀‖ ≤ c) (near : ∀ g, ‖x g - 1‖ ≤ r → ‖b g - b₀‖ ≤ η) :
    ‖overall (fun g => ((‖kernel K (x g)‖ ^ 2 : ℝ) : ℂ) * b g) - b₀‖ ≤ η + 16 * c / (K * r) := by
  have k0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have c0 : 0 ≤ c := (norm_nonneg _).trans small₀
  set ρ : ℝ := (1 + r)⁻¹ with hρ
  have ρ0 : 0 < ρ := by positivity
  have ρ1 : ρ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have ρr : 1 - ρ = r * ρ := by rw [hρ]; field_simp; ring
  have kb : ∀ g, ‖kernel K (x g)‖ ^ 2 ≤ ((√K)⁻¹ * K) ^ 2 := fun g => by gcongr; exact kernel_le K (h.size g)
  have lk : Limited fun g => ((‖kernel K (x g)‖ ^ 2 : ℝ) : ℂ) := ⟨_, fun g => by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact kb g⟩
  have lb : Limited fun g => ((‖kernel K (x g)‖ ^ 2 : ℝ) : ℂ) * b g := ⟨((√K)⁻¹ * K) ^ 2 * c, fun g => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (kb g) (small g) (norm_nonneg _) (by positivity)⟩
  have l0 : Limited fun g => -b₀ * ((‖kernel K (x g)‖ ^ 2 : ℝ) : ℂ) := by
    obtain ⟨A, hA⟩ := lk
    exact ⟨‖-b₀‖ * A, fun g => by rw [norm_mul]; gcongr; exact hA g⟩
  have lq : Limited fun g => ((‖pole ρ x g‖ ^ 2 : ℝ) : ℂ) := ⟨((1 - ρ)⁻¹) ^ 2, fun g => by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact pole_le h ρ0.le ρ1 g⟩
  have e : overall (fun g => ((‖kernel K (x g)‖ ^ 2 : ℝ) : ℂ) * b g) - b₀ = overall fun g => ((‖kernel K (x g)‖ ^ 2 : ℝ) : ℂ) * b g + -b₀ * ((‖kernel K (x g)‖ ^ 2 : ℝ) : ℂ) := by
    rw [overall_add lb l0, overall_smul _ lk, one]
    ring
  have l1 : Limited fun g => (η : ℂ) * ((‖kernel K (x g)‖ ^ 2 : ℝ) : ℂ) := by
    obtain ⟨A, hA⟩ := lk
    exact ⟨‖(η : ℂ)‖ * A, fun g => by rw [norm_mul]; gcongr; exact hA g⟩
  have l2 : Limited fun g => ((16 * c * ρ / K : ℝ) : ℂ) * ((‖pole ρ x g‖ ^ 2 : ℝ) : ℂ) := by
    obtain ⟨A, hA⟩ := lq
    exact ⟨‖((16 * c * ρ / K : ℝ) : ℂ)‖ * A, fun g => by rw [norm_mul]; gcongr; exact hA g⟩
  have ls : ∀ {f g : G → ℂ}, Limited f → Limited g → Limited fun t => f t + g t := fun ⟨A, hA⟩ ⟨B, hB⟩ => ⟨A + B, fun t => norm_add_le_of_le (hA t) (hB t)⟩
  have dom := overall_dom (ls lb l0) (ls l1 l2) fun g => by
    rw [show ((‖kernel K (x g)‖ ^ 2 : ℝ) : ℂ) * b g + -b₀ * ((‖kernel K (x g)‖ ^ 2 : ℝ) : ℂ) = ((‖kernel K (x g)‖ ^ 2 : ℝ) : ℂ) * (b g - b₀) by ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
    rcases le_or_gt ‖x g - 1‖ r with q | q
    · have : ‖kernel K (x g)‖ ^ 2 * ‖b g - b₀‖ ≤ η * ‖kernel K (x g)‖ ^ 2 := by rw [mul_comm]; gcongr; exact near g q
      have : 0 ≤ 16 * c * ρ / K * ‖pole ρ x g‖ ^ 2 := by positivity
      linarith
    · have d0 : 0 < ‖x g - 1‖ := r0.trans q
      have two : ‖b g - b₀‖ ≤ 2 * c := (norm_sub_le _ _).trans (by linarith [small g])
      have far : ‖kernel K (x g)‖ ^ 2 ≤ 4 / (K * ‖x g - 1‖ ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have := kernel_far K (h.size g)
        have sq : (‖kernel K (x g)‖ * ‖x g - 1‖) ^ 2 ≤ (2 / √K) ^ 2 := by gcongr
        rw [div_pow, Real.sq_sqrt k0.le, mul_pow, le_div_iff₀ k0] at sq
        linarith
      have dist : ‖1 - (ρ : ℂ) * x g‖ ^ 2 = (1 - ρ) ^ 2 + ρ * ‖x g - 1‖ ^ 2 := by
        have s := h.size g
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_eq_norm_sq (x g), s]
        simp only [map_mul, map_one, one_mul, mul_one, Complex.normSq_ofReal, Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.conj_re]
        ring
      have p2 : 1 / ‖x g - 1‖ ^ 2 ≤ 2 * ρ * ‖pole ρ x g‖ ^ 2 := by
        have pd : 0 < ‖1 - (ρ : ℂ) * x g‖ := norm_pos_iff.mpr (pole_ne h ρ0.le ρ1 g)
        rw [pole, norm_inv, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul, dist, ρr]
        have : r ^ 2 ≤ ‖x g - 1‖ ^ 2 := by gcongr
        have : (r * ρ) ^ 2 ≤ ρ * ‖x g - 1‖ ^ 2 := by
          rw [mul_pow]
          have : ρ ^ 2 ≤ ρ := by nlinarith
          nlinarith [sq_nonneg r, sq_nonneg ‖x g - 1‖]
        linarith
      have : ‖kernel K (x g)‖ ^ 2 * ‖b g - b₀‖ ≤ 16 * c * ρ / K * ‖pole ρ x g‖ ^ 2 := by
        calc _ ≤ 4 / (K * ‖x g - 1‖ ^ 2) * (2 * c) := by gcongr
          _ = 8 * c / K * (1 / ‖x g - 1‖ ^ 2) := by field_simp; ring
          _ ≤ 8 * c / K * (2 * ρ * ‖pole ρ x g‖ ^ 2) := by gcongr
          _ = _ := by ring
      have : 0 ≤ η * ‖kernel K (x g)‖ ^ 2 := by positivity
      linarith
  rw [e]
  refine dom.trans ?_
  rw [overall_add l1 l2, overall_smul _ lk, overall_smul _ lq, one, pole_square h ρ0.le ρ1, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
  gcongr
  rw [show 1 - ρ ^ 2 = r * ρ * (1 + ρ) by rw [← ρr]; ring]
  rw [show 16 * c * ρ / K * (r * ρ * (1 + ρ))⁻¹ = 16 * c / (K * r) * (1 + ρ)⁻¹ by field_simp]
  exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (by linarith))

#print axioms overall_dom
#print axioms kernel_far
#print axioms kernel_le
#print axioms Reading.power
#print axioms pole_far
#print axioms pole_ne
#print axioms pole_le
#print axioms pole_mean
#print axioms pole_square
#print axioms sharp
end Peaked
