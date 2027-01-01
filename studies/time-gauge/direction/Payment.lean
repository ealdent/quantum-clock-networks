import Accord
import Costly
import Likely

/- **What it costs that pairs of clocks agree.** The page before counts states in which the average hand points in a given direction. Clocks can agree without a given direction: it is enough if they point the same way, whichever it is. This page counts the states in which the pairs of clocks agree, with the same measure of agreement as in the criterion for a time. Again their share falls exponentially with the number of clocks. So clocks that agree have a low entropy, and they do not come to agree by chance. -/
namespace Payment
open scoped InnerProductSpace

variable {ι σ ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype ρ] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The average hand, as a complex number, when the hand of each clock `i` is at the position `w i`. -/
noncomputable def middle (z : ι → σ → ℂ) (w : ι → σ) : ℂ := (Fintype.card ι : ℂ)⁻¹ * ∑ i, z i (w i)

/-- The hands `a` have the values `z` in the states of the list `b`. -/
def Shows (a : ι → V →L[ℂ] V) (b : OrthonormalBasis ((ι → σ) × ρ) ℂ V) (z : ι → σ → ℂ) : Prop := ∀ i k, a i (b k) = z i (k.1 i) • b k

/-- Few places have the average hand far in one direction. -/
theorem side [Nonempty ι] (b : OrthonormalBasis ((ι → σ) × ρ) ℂ V) {x : ι → σ → ℝ} (unit : ∀ i s, |x i s| ≤ 1) (zero : ∀ i, ∑ s, x i s = 0) {s : ℝ} (s0 : 0 ≤ s) (F : Finset ((ι → σ) × ρ)) (hF : ∀ k ∈ F, s ≤ Costly.average x k.1) :
    (F.card : ℝ) ≤ Fintype.card ((ι → σ) × ρ) * Real.exp (-(Fintype.card ι * s ^ 2 / 2)) := by
  classical
  have o : Orthonormal ℂ fun j : F => b j := b.orthonormal.comp _ Subtype.val_injective
  have h := Costly.few b unit zero o s0 fun j => by
    rw [Costly.hand, Finset.sum_eq_single (j : (ι → σ) × ρ)]
    · rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1]
      simpa using hF j j.2
    · intro k _ hk
      rw [b.orthonormal.2 hk]
      simp
    · exact fun g => absurd (Finset.mem_univ _) g
  rwa [Fintype.card_coe] at h

/-- **Few places have clocks that agree.** The hands may point anywhere, as long as they point the same way. -/
theorem places [Nonempty ι] (b : OrthonormalBasis ((ι → σ) × ρ) ℂ V) {z : ι → σ → ℂ} (unit : ∀ i s, ‖z i s‖ ≤ 1) (zero : ∀ i, ∑ s, z i s = 0) {c : ℝ} (c0 : 0 ≤ c) (F : Finset ((ι → σ) × ρ)) (hF : ∀ k ∈ F, c ≤ ‖middle z k.1‖ ^ 2) :
    (F.card : ℝ) ≤ 4 * (Fintype.card ((ι → σ) × ρ) * Real.exp (-(Fintype.card ι * c / 4))) := by
  classical
  have n0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set s : ℝ := √(c / 2) with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s ^ 2 = c / 2 := Real.sq_sqrt (by linarith)
  have re : ∀ w : ι → σ, Costly.average (fun i s => (z i s).re) w = (middle z w).re := fun w => by
    rw [Costly.average, middle, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum, div_eq_inv_mul]
  have im : ∀ w : ι → σ, Costly.average (fun i s => (z i s).im) w = (middle z w).im := fun w => by
    rw [Costly.average, middle, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum, div_eq_inv_mul]
  have neg : ∀ (x : ι → σ → ℝ) w, Costly.average (fun i s => -x i s) w = -Costly.average x w := fun x w => by
    rw [Costly.average, Costly.average, Finset.sum_neg_distrib, neg_div]
  have ure : ∀ i s, |(z i s).re| ≤ 1 := fun i s => (Complex.abs_re_le_norm _).trans (unit i s)
  have uim : ∀ i s, |(z i s).im| ≤ 1 := fun i s => (Complex.abs_im_le_norm _).trans (unit i s)
  have zre : ∀ i, ∑ s, (z i s).re = 0 := fun i => by rw [← Complex.re_sum, zero]; rfl
  have zim : ∀ i, ∑ s, (z i s).im = 0 := fun i => by rw [← Complex.im_sum, zero]; rfl
  have e : ∀ x : ι → σ → ℝ, (∀ i s, |x i s| ≤ 1) → (∀ i, ∑ s, x i s = 0) → ((F.filter fun k => s ≤ Costly.average x k.1).card : ℝ) ≤ Fintype.card ((ι → σ) × ρ) * Real.exp (-(Fintype.card ι * c / 4)) := fun x h1 h2 => by
    have h := side b h1 h2 s0 (F.filter fun k => s ≤ Costly.average x k.1) fun k hk => (Finset.mem_filter.mp hk).2
    rw [s2] at h
    rwa [show (Fintype.card ι : ℝ) * c / 4 = Fintype.card ι * (c / 2) / 2 by ring]
  have h1 := e _ ure zre
  have h2 := e (fun i s => -(z i s).re) (fun i s => by rw [abs_neg]; exact ure i s) fun i => by rw [Finset.sum_neg_distrib, zre, neg_zero]
  have h3 := e _ uim zim
  have h4 := e (fun i s => -(z i s).im) (fun i s => by rw [abs_neg]; exact uim i s) fun i => by rw [Finset.sum_neg_distrib, zim, neg_zero]
  have cover : F ⊆ (F.filter fun k => s ≤ Costly.average (fun i s => (z i s).re) k.1) ∪ (F.filter fun k => s ≤ Costly.average (fun i s => -(z i s).re) k.1) ∪ ((F.filter fun k => s ≤ Costly.average (fun i s => (z i s).im) k.1) ∪ F.filter fun k => s ≤ Costly.average (fun i s => -(z i s).im) k.1) := fun k hk => by
    simp only [Finset.mem_union, Finset.mem_filter, hk, true_and]
    rw [neg (fun i s => (z i s).re), neg (fun i s => (z i s).im), re, im]
    have h := hF k hk
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    by_contra no
    push_neg at no
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := no
    have b1 : (middle z k.1).re ^ 2 < c / 2 := by rw [← s2]; exact sq_lt_sq' (by linarith) a1
    have b2 : (middle z k.1).im ^ 2 < c / 2 := by rw [← s2]; exact sq_lt_sq' (by linarith) a3
    nlinarith
  have count := (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
  have count' : (F.card : ℝ) ≤ ((F.filter fun k => s ≤ Costly.average (fun i s => (z i s).re) k.1).card + (F.filter fun k => s ≤ Costly.average (fun i s => -(z i s).re) k.1).card) + ((F.filter fun k => s ≤ Costly.average (fun i s => (z i s).im) k.1).card + (F.filter fun k => s ≤ Costly.average (fun i s => -(z i s).im) k.1).card) := by exact_mod_cast count
  linarith

/-- The agreement of the pairs is the average of the square of the average hand over all places. -/
theorem agreement {a : ι → V →L[ℂ] V} {b : OrthonormalBasis ((ι → σ) × ρ) ℂ V} {z : ι → σ → ℂ} (h : Shows a b z) (v : V) : Accord.accord a v = ∑ k, ‖⟪b k, v⟫_ℂ‖ ^ 2 * ‖middle z k.1‖ ^ 2 := by
  classical
  have m : ∀ k, Accord.mean a (b k) = middle z k.1 • b k := fun k => by
    rw [Accord.mean_apply, middle, mul_smul, Finset.sum_smul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => h i k
  have e : ∀ k, ⟪b k, Accord.mean a v⟫_ℂ = middle z k.1 * ⟪b k, v⟫_ℂ := fun k => by
    conv_lhs => rw [← b.sum_repr v, map_sum, inner_sum]
    rw [Finset.sum_eq_single k]
    · rw [map_smul, m, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1, b.repr_apply_apply]
      simp
      ring
    · intro j _ hj
      rw [map_smul, m, inner_smul_right, inner_smul_right, b.orthonormal.2 hj.symm, mul_zero, mul_zero]
    · exact fun g => absurd (Finset.mem_univ _) g
  rw [← Accord.mean_sq, ← b.sum_sq_norm_inner_right]
  exact Finset.sum_congr rfl fun k _ => by rw [e, norm_mul, mul_pow, mul_comm]

/-- **Few states have pairs of clocks that agree.** Take any list of different states in which the agreement of the pairs is at least `c`. Its length is at most the number of all states times `(8 / c) * exp (-N * c / 8)`. -/
theorem pairs [Nonempty ι] {a : ι → V →L[ℂ] V} {b : OrthonormalBasis ((ι → σ) × ρ) ℂ V} {z : ι → σ → ℂ} (h : Shows a b z) (unit : ∀ i s, ‖z i s‖ ≤ 1) (zero : ∀ i, ∑ s, z i s = 0) {J : Type*} [Fintype J] {v : J → V} (differ : Orthonormal ℂ v) {c : ℝ} (c0 : 0 < c) (agree : ∀ j, c ≤ Accord.accord a (v j)) :
    (Fintype.card J : ℝ) ≤ 8 / c * (Fintype.card ((ι → σ) × ρ) * Real.exp (-(Fintype.card ι * c / 8))) := by
  classical
  have n0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set F : Finset ((ι → σ) × ρ) := Finset.univ.filter fun k => c / 2 ≤ ‖middle z k.1‖ ^ 2 with hF
  have small : ∀ w : ι → σ, ‖middle z w‖ ^ 2 ≤ 1 := fun w => by
    refine pow_le_one₀ (norm_nonneg _) ?_
    rw [middle, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ n0, mul_one]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => unit i (w i)).trans_eq ?_)
    simp
  have each : ∀ j, c / 2 ≤ ∑ k ∈ F, ‖⟪b k, v j⟫_ℂ‖ ^ 2 := fun j => by
    have one : ∑ k, ‖⟪b k, v j⟫_ℂ‖ ^ 2 = 1 := by rw [b.sum_sq_norm_inner_right, differ.1 j, one_pow]
    have g := agree j
    rw [agreement h, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : (ι → σ) × ρ => c / 2 ≤ ‖middle z k.1‖ ^ 2)] at g
    have g1 : ∑ k ∈ Finset.univ.filter (fun k : (ι → σ) × ρ => c / 2 ≤ ‖middle z k.1‖ ^ 2), ‖⟪b k, v j⟫_ℂ‖ ^ 2 * ‖middle z k.1‖ ^ 2 ≤ ∑ k ∈ F, ‖⟪b k, v j⟫_ℂ‖ ^ 2 := Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (sq_nonneg _) (small _)
    have g2 : ∑ k ∈ Finset.univ.filter (fun k : (ι → σ) × ρ => ¬c / 2 ≤ ‖middle z k.1‖ ^ 2), ‖⟪b k, v j⟫_ℂ‖ ^ 2 * ‖middle z k.1‖ ^ 2 ≤ c / 2 := by
      calc _ ≤ ∑ k ∈ Finset.univ.filter (fun k : (ι → σ) × ρ => ¬c / 2 ≤ ‖middle z k.1‖ ^ 2), ‖⟪b k, v j⟫_ℂ‖ ^ 2 * (c / 2) := Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (not_le.mp (Finset.mem_filter.mp hk).2).le (sq_nonneg _)
        _ ≤ ∑ k, ‖⟪b k, v j⟫_ℂ‖ ^ 2 * (c / 2) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => by positivity
        _ = c / 2 := by rw [← Finset.sum_mul, one, one_mul]
    linarith
  have bessel : ∀ k, ∑ j, ‖⟪b k, v j⟫_ℂ‖ ^ 2 ≤ 1 := fun k => by
    have g := differ.sum_inner_products_le (b k) (s := Finset.univ)
    rw [b.orthonormal.1 k, one_pow] at g
    exact (Finset.sum_congr rfl fun j _ => by rw [norm_inner_symm]).trans_le g
  have total : (Fintype.card J : ℝ) * (c / 2) ≤ F.card := by
    calc _ = ∑ _j : J, c / 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ j, ∑ k ∈ F, ‖⟪b k, v j⟫_ℂ‖ ^ 2 := Finset.sum_le_sum fun j _ => each j
      _ = ∑ k ∈ F, ∑ j, ‖⟪b k, v j⟫_ℂ‖ ^ 2 := Finset.sum_comm
      _ ≤ ∑ _k ∈ F, (1 : ℝ) := Finset.sum_le_sum fun k _ => bessel k
      _ = F.card := by simp
  have few := places b unit zero (by linarith : 0 ≤ c / 2) F fun k hk => (Finset.mem_filter.mp hk).2
  rw [show (Fintype.card ι : ℝ) * (c / 2) / 4 = Fintype.card ι * c / 8 by ring] at few
  have g := total.trans few
  rw [div_mul_eq_mul_div, le_div_iff₀ c0]
  linarith

/-- **The price of a common time in entropy.** The entropy of a condition is the logarithm of the number of different states in it. If the pairs of clocks agree with at least `c` in all of these states, the entropy is below the largest one by at least `N * c / 8 - log (8 / c)`. -/
theorem price [Nonempty ι] {a : ι → V →L[ℂ] V} {b : OrthonormalBasis ((ι → σ) × ρ) ℂ V} {z : ι → σ → ℂ} (h : Shows a b z) (unit : ∀ i s, ‖z i s‖ ≤ 1) (zero : ∀ i, ∑ s, z i s = 0) {J : Type*} [Fintype J] [Nonempty J] {v : J → V} (differ : Orthonormal ℂ v) {c : ℝ} (c0 : 0 < c) (agree : ∀ j, c ≤ Accord.accord a (v j)) :
    Real.log (Fintype.card J) ≤ Real.log (Fintype.card ((ι → σ) × ρ)) - (Fintype.card ι * c / 8 - Real.log (8 / c)) := by
  have f := pairs h unit zero differ c0 agree
  have j : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have e8 : 0 < 8 / c := by positivity
  have w : (0 : ℝ) < Fintype.card ((ι → σ) × ρ) := by
    by_contra g
    exact absurd (j.trans_le f) (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos e8.le (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp g) (Real.exp_pos _).le)))
  have l := Real.log_le_log j f
  rw [Real.log_mul e8.ne' (mul_pos w (Real.exp_pos _)).ne', Real.log_mul w.ne' (Real.exp_pos _).ne', Real.log_exp] at l
  linarith

/-- **Clocks do not come to agree by chance.** The universe starts in any state of a complete list `u`, and all are equally likely. Then the law takes it, forwards or backwards, to a place where the clocks agree with at least `c` with a chance of at most `4 * exp (-N * c / 4)`. -/
theorem chance [Nonempty ι] [DecidableEq σ] [DecidableEq ρ] [Nonempty ((ι → σ) × ρ)] (b u : OrthonormalBasis ((ι → σ) × ρ) ℂ V) {z : ι → σ → ℂ} (unit : ∀ i s, ‖z i s‖ ≤ 1) (zero : ∀ i, ∑ s, z i s = 0) {c : ℝ} (c0 : 0 ≤ c) (U : V ≃ₗᵢ[ℂ] V) (F : Finset ((ι → σ) × ρ)) (hF : ∀ k ∈ F, c ≤ ‖middle z k.1‖ ^ 2) :
    (∑ j, Likely.chance (fun k : F => b k) (U (u j))) / Fintype.card ((ι → σ) × ρ) ≤ 4 * Real.exp (-(Fintype.card ι * c / 4)) ∧ (∑ j, Likely.chance (fun k : F => b k) (U.symm (u j))) / Fintype.card ((ι → σ) × ρ) ≤ 4 * Real.exp (-(Fintype.card ι * c / 4)) := by
  have o : Orthonormal ℂ fun j : F => b j := b.orthonormal.comp _ Subtype.val_injective
  have w : (0 : ℝ) < Fintype.card ((ι → σ) × ρ) := by exact_mod_cast Fintype.card_pos
  have l := Likely.both_ways U u.orthonormal o
  have r : ((Fintype.card F : ℕ) : ℝ) / Fintype.card ((ι → σ) × ρ) ≤ 4 * Real.exp (-(Fintype.card ι * c / 4)) := by
    rw [Fintype.card_coe, div_le_iff₀ w]
    have := places b unit zero c0 F hF
    linarith
  exact ⟨l.1.trans r, l.2.trans r⟩

#print axioms side
#print axioms places
#print axioms agreement
#print axioms pairs
#print axioms price
#print axioms chance
end Payment
