import Throng

/- A wave of any kind. The projection q asks if the wave has left its quiet state. Nothing else is
   assumed about its levels: there may be two of them, any finite number or infinitely many. -/
namespace Excited
open Complex Bracket ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The question if a wave has left its quiet state. -/
structure Asks (q : F →L[ℂ] F) : Prop where
  twice : q * q = q
  self : star q = q

variable {q w : F →L[ℂ] F}

theorem Asks.le_one (h : Asks q) : ‖q‖ ≤ 1 := by
  have := CStarRing.norm_star_mul_self (x := q)
  rw [h.self, h.twice] at this
  by_contra n
  push_neg at n
  nlinarith

theorem Asks.on (h : Asks q) (x : F) : ‖q x‖ ≤ ‖x‖ :=
  (q.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) h.le_one)

/-- What does not commute with the question is at most as large as the energy itself. -/
theorem Asks.br_le (h : Asks q) (w : F →L[ℂ] F) : ‖br q w‖ ≤ ‖w‖ := by
  set u : F →L[ℂ] F := (2 : ℂ) • q - 1 with hu
  have uu : star u * u = 1 := by
    have s : star u = u := by
      rw [hu, star_sub, star_smul, h.self, star_one]
      congr 2; exact conj_ofNat 2
    rw [s, hu]
    have : ((2 : ℂ) • q - 1) * ((2 : ℂ) • q - 1) = (4 : ℂ) • (q * q) - (4 : ℂ) • q + 1 := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
    rw [this, h.twice]; abel
  have u1 : ‖u‖ ≤ 1 := by
    have := CStarRing.norm_star_mul_self (x := u)
    rw [uu] at this
    have one : ‖(1 : F →L[ℂ] F)‖ ≤ 1 := norm_id_le
    nlinarith [norm_nonneg u]
  have e : br q w = (1 / 2 : ℂ) • br u w := by
    rw [hu]; unfold br
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
  have h1 := Throng.br_le u w
  have h2 : 2 * ‖u‖ * ‖w‖ ≤ 2 * ‖w‖ := by nlinarith [norm_nonneg w]
  rw [e, norm_smul]; norm_num; linarith

/-- The mean in the quiet state is taken out of the energy. -/
def Centred (q w : F →L[ℂ] F) : Prop := (1 - q) * w * (1 - q) = 0

/-- The part of the energy that takes the wave out of its quiet state. -/
noncomputable def out (q w : F →L[ℂ] F) : F →L[ℂ] F := q * w * (1 - q)

omit [CompleteSpace F] in
theorem split (h : Centred q w) : w = w * q + out q w := by
  have e : w = w * q + q * w * (1 - q) + (1 - q) * w * (1 - q) := by noncomm_ring
  unfold Centred at h
  rw [h, add_zero] at e; exact e

theorem Asks.other (h : Asks q) : Asks (1 - q) :=
  ⟨by rw [sub_mul, one_mul, mul_sub, mul_one, h.twice]; abel, by rw [star_sub, star_one, h.self]⟩

theorem out_le (h : Asks q) (w : F →L[ℂ] F) : ‖out q w‖ ≤ ‖w‖ := by
  have h1 := h.le_one
  have h2 := h.other.le_one
  calc _ ≤ ‖q * w‖ * ‖1 - q‖ := norm_mul_le _ _
    _ ≤ ‖q‖ * ‖w‖ * ‖1 - q‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 1 * ‖w‖ * 1 := by gcongr
    _ = ‖w‖ := by ring

theorem out_star (h : Asks q) (s : star w = w) : star (out q w) = (1 - q) * w * q := by
  unfold out; rw [star_mul, star_mul, h.self, h.other.self, s, mul_assoc]

theorem out_star_on (h : Asks q) (s : star w = w) (x : F) : ‖star (out q w) x‖ ≤ ‖w‖ * ‖q x‖ := by
  rw [out_star h s]
  change ‖(1 - q) (w (q x))‖ ≤ _
  exact (h.other.on _).trans (w.le_opNorm _)

/-- **The energy of all waves on a state.** Only the waves that have left their quiet states count
    one by one. What the quiet ones vary by themselves adds like independent errors. -/
theorem on_state {q w : ℕ → F →L[ℂ] F} (hq : ∀ j, Asks (q j)) (hs : ∀ j, star (w j) = w j) (hc : ∀ j, Centred (q j) (w j))
    (ww : ∀ i j, i ≠ j → Commute (w i) (w j)) (qw : ∀ i j, i ≠ j → Commute (q i) (w j)) (qq : ∀ i j, i ≠ j → Commute (q i) (q j)) (m : ℕ) (x : F) :
    ‖(∑ j ∈ Finset.range m, w j) x‖ ≤ 2 * ∑ j ∈ Finset.range m, ‖w j‖ * ‖q j x‖ + Real.sqrt (∑ j ∈ Finset.range m, ‖w j‖ ^ 2) * ‖x‖ := by
  set A := ∑ j ∈ Finset.range m, ‖w j‖ * ‖q j x‖ with hA
  set V := ∑ j ∈ Finset.range m, ‖w j‖ ^ 2 with hV
  have A0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have V0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => by positivity
  set D := ∑ j ∈ Finset.range m, star (out (q j) (w j)) with hD
  have sD : star D = ∑ j ∈ Finset.range m, out (q j) (w j) := by
    rw [hD, star_sum]; exact Finset.sum_congr rfl fun j _ => star_star _
  have cut : ∀ i j, i ≠ j → Commute (1 - q i) (w j) := fun i j ne => (Commute.one_left _).sub_left (qw i j ne)
  have com : ∀ i j, i ≠ j → Commute (star (out (q i) (w i))) (out (q j) (w j)) := fun i j ne => by
    rw [out_star (hq i) (hs i)]
    have a1 : Commute (1 - q i) (1 - q j) := ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (qq i j ne)))
    have a2 : Commute (q i) (1 - q j) := (Commute.one_right _).sub_right (qq i j ne)
    have a3 : Commute (1 - q i) (q j) := (Commute.one_left _).sub_left (qq i j ne)
    have a4 : Commute (w i) (q j) := (qw j i ne.symm).symm
    have a5 : Commute (w i) (1 - q j) := (cut j i ne.symm).symm
    unfold out
    exact ((((a3.mul_right (cut i j ne)).mul_right a1).mul_left ((a4.mul_right (ww i j ne)).mul_right a5))).mul_left (((qq i j ne).mul_right (qw i j ne)).mul_right a2)
  have b := Throng.br_sum com m
  have half : ∀ j, (inner ℂ x (br (star (out (q j) (w j))) (out (q j) (w j)) x)).re ≤ ‖w j‖ ^ 2 * ‖x‖ ^ 2 := fun j => by
    set X := out (q j) (w j) with hX
    have h1 : inner ℂ x (star X (X x)) = inner ℂ (X x) (X x) := by rw [star_eq_adjoint, adjoint_inner_right]
    have h2 : inner ℂ x (X (star X x)) = inner ℂ (star X x) (star X x) := by rw [star_eq_adjoint, adjoint_inner_left]
    have h3 : inner ℂ x (br (star X) X x) = inner ℂ (X x) (X x) - inner ℂ (star X x) (star X x) := by rw [← h1, ← h2, ← inner_sub_right]; rfl
    have h4 : (inner ℂ x (br (star X) X x)).re = ‖X x‖ ^ 2 - ‖star X x‖ ^ 2 := by
      rw [h3]; simp only [inner_self_eq_norm_sq_to_K, sub_re]; norm_cast
    have h5 : ‖X x‖ ≤ ‖w j‖ * ‖x‖ := (X.le_opNorm x).trans (mul_le_mul_of_nonneg_right (out_le (hq j) _) (norm_nonneg _))
    rw [h4]
    nlinarith [sq_nonneg ‖star X x‖, pow_le_pow_left₀ (norm_nonneg _) h5 2]
  have nD : ‖D x‖ ≤ A := by
    rw [hD, sum_apply]
    exact norm_sum_le_of_le _ fun j _ => out_star_on (hq j) (hs j) x
  have sq1 : ‖star D x‖ ^ 2 ≤ ‖D x‖ ^ 2 + V * ‖x‖ ^ 2 := by
    have h1 : inner ℂ x (D (star D x)) = inner ℂ (star D x) (star D x) := by rw [star_eq_adjoint, adjoint_inner_left]
    have h2 : inner ℂ x (star D (D x)) = inner ℂ (D x) (D x) := by rw [star_eq_adjoint, adjoint_inner_right]
    have h3 : inner ℂ x (br D (star D) x) = inner ℂ (star D x) (star D x) - inner ℂ (D x) (D x) := by rw [← h1, ← h2, ← inner_sub_right]; rfl
    have h4 : (inner ℂ x (br D (star D) x)).re = ‖star D x‖ ^ 2 - ‖D x‖ ^ 2 := by
      rw [h3]; simp only [inner_self_eq_norm_sq_to_K, sub_re]; norm_cast
    have h5 : (inner ℂ x (br D (star D) x)).re ≤ V * ‖x‖ ^ 2 := by
      rw [sD, hD, b, sum_apply, inner_sum, re_sum, hV, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => half j
    linarith
  have sq2 : ‖star D x‖ ≤ A + Real.sqrt V * ‖x‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have p : 0 ≤ A * (Real.sqrt V * ‖x‖) := by positivity
    have q := Real.sq_sqrt V0
    have d := pow_le_pow_left₀ (norm_nonneg _) nD 2
    calc _ ≤ A ^ 2 + (Real.sqrt V * ‖x‖) ^ 2 := by rw [mul_pow, q]; linarith
      _ ≤ _ := by nlinarith
  have e : ∑ j ∈ Finset.range m, w j = ∑ j ∈ Finset.range m, w j * q j + star D := by
    rw [sD, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => split (hc j)
  have first : ‖(∑ j ∈ Finset.range m, w j * q j) x‖ ≤ A := by
    rw [sum_apply]; exact norm_sum_le_of_le _ fun j _ => (w j).le_opNorm (q j x)
  rw [e, add_apply]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ A + (A + Real.sqrt V * ‖x‖) := add_le_add first sq2
    _ = _ := by ring

#print axioms Asks.br_le
#print axioms split
#print axioms on_state
end Excited
