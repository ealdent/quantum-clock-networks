import Nearnumber

/- **A turning body with one exact energy has a nearly sharp angular momentum, except for its sign.** The body can turn about one axis. Its angular momentum is a whole number `n`, positive or negative, and `e n` is the energy of turning. The body acts on matter with the energy `h` through its angle `θ`, by the quantity `2 cos θ` times `d`. This changes `n` by one. `φ n` is the state of the matter that belongs to the angular momentum `n`, and `Quiet` is the equation "energy times state = `E` times state". If `e` grows at least evenly on both sides of `± N`, and `E` is near `e N`, then `n` can differ from `N` or from `- N` only by a few units (`near_spin`). The bound does not depend on `N`. -/
namespace Spinnumber
open ContinuousLinearMap

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- What the energies of matter and interaction make of `φ`, at the angular momentum `n`. -/
noncomputable def acted (h d : W →L[ℂ] W) (φ : ℤ → W) (n : ℤ) : W := h (φ n) + d (φ (n - 1)) + d (φ (n + 1))

/-- **The equation without time for matter and a turning body.** The state `φ` has the length one. For every angular momentum `n` the energies of the body, of the matter and of the interaction add up to `E`. -/
structure Quiet (e : ℤ → ℝ) (h d : W →L[ℂ] W) (E : ℝ) (φ : ℤ → W) : Prop where
  one : HasSum (fun n => ‖φ n‖ ^ 2) 1
  rule : ∀ n : ℤ, ((E - e n : ℝ) : ℂ) • φ n = acted h d φ n

/-- One more than the distance of `n` from the nearer one of `N` and `- N`. -/
noncomputable def off (N : ℕ) (n : ℤ) : ℝ := 1 + |(|(n : ℝ)|) - N|

theorem off_one (N : ℕ) (n : ℤ) : 1 ≤ off N n := le_add_of_nonneg_right (abs_nonneg _)

theorem off_next (N : ℕ) {n m : ℤ} (next : |(n : ℝ) - m| ≤ 1) : off N n ≤ 2 * off N m := by
  have a := off_one N m
  have t := abs_sub_abs_le_abs_sub (|(n : ℝ)| - N) (|(m : ℝ)| - N)
  rw [show |(n : ℝ)| - N - (|(m : ℝ)| - N) = |(n : ℝ)| - |(m : ℝ)| by ring] at t
  have u := (t.trans (abs_abs_sub_abs_le _ _)).trans next
  unfold off at *
  linarith

theorem off_nat (N n : ℕ) : off N n = Nearnumber.away N n := by simp [off, Nearnumber.away]

theorem off_neg (N : ℕ) (n : ℤ) : off N (-n) = off N n := by simp [off]

/-- The angular momentum and its two neighbours. -/
theorem three {e : ℤ → ℝ} {h d : W →L[ℂ] W} {φ : ℤ → W} {E a c D G H : ℝ} {N : ℕ} (up : ∀ n : ℤ, a * |(|(n : ℝ)|) - N| ≤ |e n - c|) (hE : |E - c| ≤ H) (hD : ‖h‖ ≤ D) (hG : ‖d‖ ≤ G) {n : ℤ} (rule : ((E - e n : ℝ) : ℂ) • φ n = acted h d φ n) :
    a * off N n * ‖φ n‖ ≤ (D + H + a) * ‖φ n‖ + G * (‖φ (n - 1)‖ + ‖φ (n + 1)‖) := by
  have k := congrArg norm rule
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs] at k
  have b : ∀ m, ‖d (φ m)‖ ≤ G * ‖φ m‖ := fun m => (d.le_opNorm _).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
  have b' : ‖h (φ n)‖ ≤ D * ‖φ n‖ := (h.le_opNorm _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  have s : ‖acted h d φ n‖ ≤ D * ‖φ n‖ + G * (‖φ (n - 1)‖ + ‖φ (n + 1)‖) := by
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add b' (b _))) (b _)).trans (le_of_eq (by ring)))
  have t := abs_sub_abs_le_abs_sub (e n - c) (E - c)
  rw [show e n - c - (E - c) = -(E - e n) by ring, abs_neg] at t
  have u := up n
  have v : a * off N n - a - H ≤ |E - e n| := by unfold off; linarith
  have w := mul_le_mul_of_nonneg_right v (norm_nonneg (φ n))
  linarith

/-- **The angular momentum is nearly sharp, except for its sign.** The constant `C` does not depend on `N`. The equation is only needed where the state is not zero. -/
theorem near_spin {a D G H : ℝ} (a0 : 0 < a) (D0 : 0 ≤ D) (G0 : 0 ≤ G) (H0 : 0 ≤ H) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : ℤ → ℝ) (h d : W →L[ℂ] W) (φ : ℤ → W) (E c : ℝ) (N : ℕ), (∀ n : ℤ, a * |(|(n : ℝ)|) - N| ≤ |e n - c|) → |E - c| ≤ H → ‖h‖ ≤ D → ‖d‖ ≤ G → (∀ n, ‖φ n‖ ≤ 1) → (∀ n, φ n = 0 ∨ ((E - e n : ℝ) : ℂ) • φ n = acted h d φ n) → ∀ n, ‖φ n‖ * off N n ^ k ≤ C := by
  induction k with
  | zero => exact ⟨1, zero_le_one, fun e h d φ E c N _ _ _ _ short _ n => by rw [pow_zero, mul_one]; exact short n⟩
  | succ k ih =>
    obtain ⟨C, C0, hC⟩ := ih
    refine ⟨C * ((D + H + a) + 2 * 2 ^ k * G) / a, by positivity, fun e h d φ E c N up hE hD hG short rule n => ?_⟩
    have b := hC e h d φ E c N up hE hD hG short rule
    set w := off N n with hw
    have w1 : 1 ≤ w := off_one N n
    rcases rule n with zero | r
    · rw [zero, norm_zero, zero_mul]
      positivity
    have near : ∀ m : ℤ, |(n : ℝ) - m| ≤ 1 → ‖φ m‖ * w ^ k ≤ 2 ^ k * C := fun m le => by
      have x := pow_le_pow_left₀ (by linarith) (off_next N le) k
      have y := mul_le_mul_of_nonneg_left x (norm_nonneg (φ m))
      have z := mul_le_mul_of_nonneg_left (b m) (by positivity : (0 : ℝ) ≤ 2 ^ k)
      rw [mul_pow] at y
      linarith
    have n1 := near (n - 1) (by push_cast; norm_num)
    have n2 := near (n + 1) (by push_cast; rw [show (n : ℝ) - (n + 1) = -1 by ring]; norm_num)
    have t := mul_le_mul_of_nonneg_right (three up hE hD hG r) (by positivity : 0 ≤ w ^ k)
    rw [← hw] at t
    have p1 := mul_le_mul_of_nonneg_left (b n) (by positivity : 0 ≤ D + H + a)
    have p2 := mul_le_mul_of_nonneg_left (add_le_add n1 n2) G0
    rw [le_div_iff₀ a0]
    calc ‖φ n‖ * w ^ (k + 1) * a = a * w * ‖φ n‖ * w ^ k := by ring
      _ ≤ _ := t
      _ = (D + H + a) * (‖φ n‖ * w ^ k) + G * (‖φ (n - 1)‖ * w ^ k + ‖φ (n + 1)‖ * w ^ k) := by ring
      _ ≤ (D + H + a) * C + G * (2 ^ k * C + 2 ^ k * C) := add_le_add p1 p2
      _ = _ := by ring

theorem Quiet.short {e : ℤ → ℝ} {E : ℝ} {h d : W →L[ℂ] W} {φ : ℤ → W} (s : Quiet e h d E φ) (n : ℤ) : ‖φ n‖ ≤ 1 :=
  (sq_le_one_iff₀ (norm_nonneg _)).mp (le_hasSum s.one n fun _ _ => sq_nonneg _)

/-- The sum of one over the squares of the distances has a bound that does not depend on `N`. -/
theorem squares_both : ∃ S : ℝ, 0 ≤ S ∧ ∀ (N : ℕ) (B : Finset ℤ), ∑ n ∈ B, (off N n ^ 2)⁻¹ ≤ S := by
  classical
  obtain ⟨S, S0, add⟩ := Nearnumber.squares_add
  refine ⟨2 * S, by positivity, fun N B => ?_⟩
  have sub : B ⊆ (B.image Int.natAbs).image (fun n : ℕ => (n : ℤ)) ∪ (B.image Int.natAbs).image (fun n : ℕ => -(n : ℤ)) := fun n hn => by
    have k := Finset.mem_image_of_mem Int.natAbs hn
    rcases Int.natAbs_eq n with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, k, h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, k, h.symm⟩)
  have pos : ∀ n : ℤ, 0 ≤ (off N n ^ 2)⁻¹ := fun n => by positivity
  have s1 : ∑ n ∈ (B.image Int.natAbs).image (fun n : ℕ => (n : ℤ)), (off N n ^ 2)⁻¹ ≤ S := by
    rw [Finset.sum_image fun a _ b _ e => by exact_mod_cast e]
    simp only [off_nat]
    exact add N _
  have s2 : ∑ n ∈ (B.image Int.natAbs).image (fun n : ℕ => -(n : ℤ)), (off N n ^ 2)⁻¹ ≤ S := by
    rw [Finset.sum_image fun a _ b _ e => by exact_mod_cast neg_injective e]
    simp only [off_neg, off_nat]
    exact add N _
  have u := Finset.sum_le_sum_of_subset_of_nonneg sub fun n _ _ => pos n
  have v := Finset.sum_union_inter (s₁ := (B.image Int.natAbs).image (fun n : ℕ => (n : ℤ))) (s₂ := (B.image Int.natAbs).image (fun n : ℕ => -(n : ℤ))) (f := fun n => (off N n ^ 2)⁻¹)
  have w : 0 ≤ ∑ n ∈ (B.image Int.natAbs).image (fun n : ℕ => (n : ℤ)) ∩ (B.image Int.natAbs).image (fun n : ℕ => -(n : ℤ)), (off N n ^ 2)⁻¹ := Finset.sum_nonneg fun n _ => pos n
  linarith

#print axioms off_one
#print axioms off_next
#print axioms off_nat
#print axioms off_neg
#print axioms three
#print axioms near_spin
#print axioms Quiet.short
#print axioms squares_both
end Spinnumber
