import Pairs

/- Many waves with two levels each. What a commutator with their whole energy can be is bounded by sums
   over the waves, because each wave commutes with all others. -/
namespace Throng
open Complex Bracket ContinuousLinearMap Pairs

section ring
variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

omit [NormedAlgebra ℂ R] in
/-- If different members commute, only equal ones are left in the commutator of two sums. -/
theorem br_sum {X Y : ℕ → R} (c : ∀ i j, i ≠ j → Commute (X i) (Y j)) (m : ℕ) :
    br (∑ i ∈ Finset.range m, X i) (∑ i ∈ Finset.range m, Y i) = ∑ i ∈ Finset.range m, br (X i) (Y i) := by
  unfold br
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun i j => Y i * X j), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_eq_single_of_mem i hi fun j _ ne => sub_eq_zero.mpr (c i j ne.symm)

omit [NormedAlgebra ℂ R] in
theorem br_le (X Y : R) : ‖br X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  have := norm_sub_le (X * Y) (Y * X)
  have h1 := norm_mul_le X Y
  have h2 := norm_mul_le Y X
  unfold br; linarith

theorem br_smul (c : ℂ) (X Y : R) : br (c • X) Y = c • br X Y := by
  unfold br; rw [smul_mul_assoc, mul_smul_comm, smul_sub]
end ring

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {d : ℕ → F →L[ℂ] F} {δ : ℕ → ℂ} {z : ℕ → ℝ}

/-- What commutes with a wave commutes with its energy. -/
theorem with_wave {T e : F →L[ℂ] F} (h1 : Commute T e) (h2 : Commute T (star e)) (a : ℂ) (t : ℝ) : Commute T (wave e a t) :=
  ((h1.smul_right a).add_right (h2.smul_right _)).add_right ((h2.mul_right h1).smul_right _)

theorem d_star (t : Two d) {i j : ℕ} (ne : i ≠ j) : Commute (d i) (star (d j)) := (t.apart' j i ne.symm).symm
theorem star_star' (t : Two d) {i j : ℕ} (ne : i ≠ j) : Commute (star (d i)) (star (d j)) := (t.apart i j ne).star_star
theorem num_d (t : Two d) {i j : ℕ} (ne : i ≠ j) : Commute (star (d i) * d i) (d j) := (t.apart' i j ne).mul_left (t.apart i j ne)
theorem num_star (t : Two d) {i j : ℕ} (ne : i ≠ j) : Commute (star (d i) * d i) (star (d j)) := (star_star' t ne).mul_left (d_star t ne)
theorem d_wave (t : Two d) {i j : ℕ} (ne : i ≠ j) : Commute (d i) (wave (d j) (δ j) (z j)) := with_wave (t.apart i j ne) (d_star t ne) _ _
theorem star_wave (t : Two d) {i j : ℕ} (ne : i ≠ j) : Commute (star (d i)) (wave (d j) (δ j) (z j)) := with_wave (t.apart' i j ne) (star_star' t ne) _ _
theorem num_wave (t : Two d) {i j : ℕ} (ne : i ≠ j) : Commute (star (d i) * d i) (wave (d j) (δ j) (z j)) := with_wave (num_d t ne) (num_star t ne) _ _
theorem wave_wave (t : Two d) {i j : ℕ} (ne : i ≠ j) : Commute (wave (d i) (δ i) (z i)) (wave (d j) (δ j) (z j)) :=
  (with_wave (d_wave t ne.symm).symm (star_wave t ne.symm).symm _ _)

/-- **Commutators with the energy of all waves.** X takes one operator from each wave, such as d j or
    the number star (d j) * d j, with a weight α j. -/
theorem all_le (t : Two d) {X : ℕ → F →L[ℂ] F} {y q : ℕ → ℝ} (cX : ∀ i j, i ≠ j → Commute (X i) (wave (d j) (δ j) (z j)))
    (hX : ∀ j, ‖br (X j) (wave (d j) (δ j) (z j))‖ ≤ y j) (hq : ∀ j, ‖wave (d j) (δ j) (z j)‖ ≤ q j) (α : ℕ → ℂ) (m : ℕ) :
    ‖br (∑ j ∈ Finset.range m, α j • X j) (∑ j ∈ Finset.range m, wave (d j) (δ j) (z j))‖ ≤ ∑ j ∈ Finset.range m, ‖α j‖ * y j ∧
      ‖br (∑ j ∈ Finset.range m, wave (d j) (δ j) (z j)) (br (∑ j ∈ Finset.range m, α j • X j) (∑ j ∈ Finset.range m, wave (d j) (δ j) (z j)))‖ ≤
        ∑ j ∈ Finset.range m, ‖α j‖ * (2 * q j * y j) := by
  have c1 : ∀ i j, i ≠ j → Commute (α i • X i) (wave (d j) (δ j) (z j)) := fun i j ne => (cX i j ne).smul_left _
  have c2 : ∀ i j, i ≠ j → Commute (wave (d i) (δ i) (z i)) (br (α j • X j) (wave (d j) (δ j) (z j))) := fun i j ne =>
    ((c1 j i ne.symm).symm.mul_right (wave_wave t ne)).sub_right ((wave_wave t ne).mul_right (c1 j i ne.symm).symm)
  have n1 : ∀ j, ‖br (α j • X j) (wave (d j) (δ j) (z j))‖ ≤ ‖α j‖ * y j := fun j => by
    rw [br_smul, norm_smul]; exact mul_le_mul_of_nonneg_left (hX j) (norm_nonneg _)
  rw [br_sum c1, br_sum c2]
  refine ⟨norm_sum_le_of_le _ fun j _ => n1 j, norm_sum_le_of_le _ fun j _ => ?_⟩
  have q0 : 0 ≤ q j := (norm_nonneg _).trans (hq j)
  calc _ ≤ 2 * ‖wave (d j) (δ j) (z j)‖ * ‖br (α j • X j) (wave (d j) (δ j) (z j))‖ := br_le _ _
    _ ≤ 2 * q j * (‖α j‖ * y j) := mul_le_mul (by linarith [hq j]) (n1 j) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- **The energy of all waves on a state**, by what takes waves back to their quiet states and by the
    number of waves that are not quiet. The last term is what the quiet waves vary by themselves. -/
theorem on_state (t : Two d) (m : ℕ) (x : F) :
    ‖(∑ j ∈ Finset.range m, wave (d j) (δ j) (z j)) x‖ ≤ 2 * ‖(∑ j ∈ Finset.range m, δ j • d j) x‖ + ‖(∑ j ∈ Finset.range m, (z j : ℂ) • (star (d j) * d j)) x‖ +
      Real.sqrt (∑ j ∈ Finset.range m, ‖δ j‖ ^ 2) * ‖x‖ := by
  set D := ∑ j ∈ Finset.range m, δ j • d j with hD
  set Z := ∑ j ∈ Finset.range m, (z j : ℂ) • (star (d j) * d j) with hZ
  have sD : star D = ∑ j ∈ Finset.range m, (starRingEnd ℂ (δ j)) • star (d j) := by
    rw [hD, star_sum]; exact Finset.sum_congr rfl fun j _ => by rw [star_smul]; rfl
  have k : ∑ j ∈ Finset.range m, wave (d j) (δ j) (z j) = D + star D + Z := by
    rw [sD, hD, hZ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; rfl
  have b : ‖br D (star D)‖ ≤ ∑ j ∈ Finset.range m, ‖δ j‖ ^ 2 := by
    rw [sD, hD, br_sum fun i j ne => ((d_star t ne).smul_left _).smul_right _]
    refine norm_sum_le_of_le _ fun j _ => ?_
    have : br (δ j • d j) ((starRingEnd ℂ (δ j)) • star (d j)) = (δ j * starRingEnd ℂ (δ j)) • (d j * star (d j) - star (d j) * d j) := by
      unfold br; simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]; rw [mul_comm (starRingEnd ℂ (δ j))]
    rw [this, norm_smul, norm_mul, RCLike.norm_conj, ← sq]
    exact mul_le_of_le_one_right (sq_nonneg _) (swap_le (t.zero j) (t.one j))
  have s0 : 0 ≤ ∑ j ∈ Finset.range m, ‖δ j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have sq1 : ‖star D x‖ ^ 2 ≤ ‖D x‖ ^ 2 + (∑ j ∈ Finset.range m, ‖δ j‖ ^ 2) * ‖x‖ ^ 2 := by
    have h1 : inner ℂ x (D (star D x)) = inner ℂ (star D x) (star D x) := by rw [star_eq_adjoint, adjoint_inner_left]
    have h2 : inner ℂ x (star D (D x)) = inner ℂ (D x) (D x) := by rw [star_eq_adjoint, adjoint_inner_right]
    have h3 : inner ℂ x (br D (star D) x) = inner ℂ (star D x) (star D x) - inner ℂ (D x) (D x) := by
      rw [← h1, ← h2, ← inner_sub_right]; rfl
    have h4 := congrArg re h3
    simp only [inner_self_eq_norm_sq_to_K, sub_re] at h4
    have h5 : (inner ℂ x (br D (star D) x)).re = ‖star D x‖ ^ 2 - ‖D x‖ ^ 2 := by rw [h4]; norm_cast
    have h6 : (inner ℂ x (br D (star D) x)).re ≤ ‖x‖ * (‖br D (star D)‖ * ‖x‖) :=
      (re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)))
    nlinarith [mul_le_mul_of_nonneg_right b (sq_nonneg ‖x‖)]
  have sq2 : ‖star D x‖ ≤ ‖D x‖ + Real.sqrt (∑ j ∈ Finset.range m, ‖δ j‖ ^ 2) * ‖x‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have p : 0 ≤ ‖D x‖ * (Real.sqrt (∑ j ∈ Finset.range m, ‖δ j‖ ^ 2) * ‖x‖) := by positivity
    have := Real.sq_sqrt s0
    calc _ ≤ _ := sq1
      _ = ‖D x‖ ^ 2 + (Real.sqrt (∑ j ∈ Finset.range m, ‖δ j‖ ^ 2) * ‖x‖) ^ 2 := by rw [mul_pow, this]
      _ ≤ _ := by nlinarith
  rw [k]
  calc _ ≤ ‖D x‖ + ‖star D x‖ + ‖Z x‖ := norm_add₃_le
    _ ≤ _ := by linarith

#print axioms br_sum
#print axioms all_le
#print axioms on_state
end Throng
