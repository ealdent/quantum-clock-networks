import Calm
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/- What the square of the energy does to several waves at once. The energy of all waves is a sum, so its
   square ties each wave to every other. -/
namespace Between
open Filter Topology Complex Set Reach

/-- **The other waves act on one wave only through their mean energy.** H is the energy of one wave
    at some time, X is anything that belongs to this wave, at any time, and R is the energy of all others. In a state
    without ties between the wave and the others, the first-order change of X that comes from (H + R)² is the one from H²
    and one more term, which is the change that H alone would make, times twice the mean of R. -/
theorem through_mean {A : Type*} [Ring A] [Algebra ℂ A] (ω : A →ₗ[ℂ] ℂ) {H X R : A} (h : Commute H R) (x : Commute X R)
    (free : ∀ y ∈ Algebra.adjoin ℂ {H, X}, ω (y * R) = ω y * ω R) :
    ω ((H + R) ^ 2 * X - X * (H + R) ^ 2) = ω (H ^ 2 * X - X * H ^ 2) + 2 * ω R * ω (H * X - X * H) := by
  have h' := h.eq
  have x' := x.eq
  have e : (H + R) ^ 2 * X - X * (H + R) ^ 2 = (H ^ 2 * X - X * H ^ 2) + ((H * X - X * H) * R + (H * X - X * H) * R) := by
    have r1 : R * X = X * R := x'.symm
    have r2 : R * H = H * R := h'.symm
    have a1 : R * H * X = H * X * R := by rw [r2, mul_assoc, r1, mul_assoc]
    have a2 : R * (R * X) = X * R * R := by rw [r1, ← mul_assoc, r1]
    have a3 : H * (R * X) = H * X * R := by rw [r1, mul_assoc]
    have e1 : (H + R) ^ 2 * X = H ^ 2 * X + H * X * R + H * X * R + X * R * R := by
      calc (H + R) ^ 2 * X = H ^ 2 * X + H * (R * X) + R * H * X + R * (R * X) := by noncomm_ring
        _ = _ := by rw [a1, a2, a3]
    have e2 : X * (H + R) ^ 2 = X * H ^ 2 + X * H * R + X * H * R + X * R * R := by
      calc X * (H + R) ^ 2 = X * H ^ 2 + X * H * R + X * (R * H) + X * R * R := by noncomm_ring
        _ = _ := by rw [r2]; noncomm_ring
    rw [e1, e2]; noncomm_ring
  have m : H * X - X * H ∈ Algebra.adjoin ℂ {H, X} := by
    have a : H ∈ Algebra.adjoin ℂ {H, X} := Algebra.subset_adjoin (by simp)
    have b : X ∈ Algebra.adjoin ℂ {H, X} := Algebra.subset_adjoin (by simp)
    exact sub_mem (mul_mem a b) (mul_mem b a)
  rw [e, map_add, map_add, free _ m]; ring

/-- **If the mean energies are taken out, each wave changes as if it were alone**, for any number of others. -/
theorem as_if_alone {A ι : Type*} [Ring A] [Algebra ℂ A] (ω : A →ₗ[ℂ] ℂ) {H X : A} (s : Finset ι) (K : ι → A)
    (h : ∀ j ∈ s, Commute H (K j)) (x : ∀ j ∈ s, Commute X (K j)) (mean : ∀ j ∈ s, ω (K j) = 0)
    (free : ∀ j ∈ s, ∀ y ∈ Algebra.adjoin ℂ {H, X}, ω (y * K j) = ω y * ω (K j)) :
    ω ((H + ∑ j ∈ s, K j) ^ 2 * X - X * (H + ∑ j ∈ s, K j) ^ 2) = ω (H ^ 2 * X - X * H ^ 2) := by
  have z : ω (∑ j ∈ s, K j) = 0 := by rw [map_sum]; exact Finset.sum_eq_zero mean
  rw [through_mean ω (Commute.sum_right _ _ _ h) (Commute.sum_right _ _ _ x), z, mul_zero, zero_mul, add_zero]
  intro y hy
  rw [z, mul_zero, Finset.mul_sum, map_sum]
  exact Finset.sum_eq_zero fun j hj => by rw [free j hj y hy, mean j hj, mul_zero]

/-- The width and the energy of `Calm`, for a wave with wave number k. -/
noncomputable def still (k η : ℝ) : ℂ := -I * k ^ 2 / (η * (1 - I * (k * η)))
noncomputable def energy (k η : ℝ) : ℂ := k ^ 2 / η ^ 2 - η ^ 2 * still k η ^ 2

theorem ne' (k η : ℝ) : (1 - I * (k * η) : ℂ) ≠ 0 := by
  have := ne (k * η); push_cast at this; exact this

theorem energy_is (k : ℝ) {η : ℝ} (h : η ≠ 0) : energy k η = k ^ 2 * (1 - 2 * I * (k * η)) / (η ^ 2 * (1 - I * (k * η)) ^ 2) := by
  have h0 : (η : ℂ) ≠ 0 := by exact_mod_cast h
  have h1 := ne' k η
  unfold energy still
  generalize hp : (1 - I * (k * η) : ℂ) = p at h1 ⊢
  field_simp
  subst hp
  ring_nf

theorem still_re (k : ℝ) {η : ℝ} (h : η ≠ 0) : (still k η).re = k ^ 3 / (1 + (k * η) ^ 2) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [still]
  have e : still k η = ((k ^ 3 : ℝ) : ℂ) * Calm.still (k * η) := by
    have h0 : (η : ℂ) ≠ 0 := by exact_mod_cast h
    have k0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have h1 := ne' k η
    unfold still Calm.still; push_cast; field_simp
  rw [e, re_ofReal_mul, Calm.still_re (mul_ne_zero hk h)]; ring

/-- **The equation for the tie between two waves.** The state has the factor
    1 - κ G x² y²/2, with x and y the amplitudes of the two. -/
def Tied (a b : ℝ) (G : ℝ → ℂ) (t : ℝ) : Prop :=
  ∀ η ∈ Ioo t 0, HasDerivAt G (-I * (2 * η ^ 2 * (still a η + still b η) * G η + η ^ 4 / 2 * (energy a η * energy b η))) η

/-- What takes the damping out. -/
noncomputable def U (a b η : ℝ) : ℂ := u (a * η) ^ 2 * u (b * η) ^ 2

theorem U_ne (a b η : ℝ) : U a b η ≠ 0 := mul_ne_zero (pow_ne_zero _ (u_ne _)) (pow_ne_zero _ (u_ne _))

theorem u_scaled (k η : ℝ) : HasDerivAt (fun η => u (k * η)) (k ^ 2 * η / (1 - I * (k * η)) * u (k * η)) η := by
  have h := (u_rate (k * η)).scomp η ((hasDerivAt_id η).const_mul k)
  refine h.congr_deriv ?_
  rw [mul_one, real_smul]; push_cast; ring

theorem U_rate (a b η : ℝ) : HasDerivAt (U a b) ((2 * (a ^ 2 * η / (1 - I * (a * η))) + 2 * (b ^ 2 * η / (1 - I * (b * η)))) * U a b η) η := by
  refine (((u_scaled a η).fun_pow 2).fun_mul ((u_scaled b η).fun_pow 2)).congr_deriv ?_
  unfold U; push_cast; ring

/-- **The tie stops**, whatever it is at the start. -/
theorem tie_stops {a b t : ℝ} {G : ℝ → ℂ} (t0 : t < 0) (e : Tied a b G t) : ∃ L, Tendsto G (𝓝[<] 0) (𝓝 L) := by
  set s : ℝ → ℂ := fun η => -(I / 2) * (a ^ 2 * b ^ 2) * ((1 - 2 * I * (a * η)) * (1 - 2 * I * (b * η))) * (exp (I * (a * η)) ^ 2 * exp (I * (b * η)) ^ 2) with hs
  have c : Continuous s := by rw [hs]; fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := t) (b := 0)).exists_bound_of_continuousOn c.continuousOn
  obtain ⟨L, hL⟩ := bounded_rate (f := fun η => U a b η * G η) (f' := s) t0
    (fun η h => by
      refine ((U_rate a b η).fun_mul (e η h)).congr_deriv ?_
      have h0 : (η : ℂ) ≠ 0 := by exact_mod_cast h.2.ne
      have ha := ne' a η
      have hb := ne' b η
      rw [energy_is a h.2.ne, energy_is b h.2.ne]
      simp only [hs, U, u, still]
      push_cast
      generalize exp (I * (a * η)) = p
      generalize exp (I * (b * η)) = q
      generalize G η = g
      generalize ea : (1 - I * (a * η) : ℂ) = x at ha ⊢
      generalize eb : (1 - I * (b * η) : ℂ) = y at hb ⊢
      field_simp
      ring_nf
      simp only [I_sq]
      ring)
    (fun η h => hM η ⟨h.1.le, h.2.le⟩)
  have cu : Tendsto (fun η => (U a b η)⁻¹) (𝓝[<] 0) (𝓝 ((U a b 0)⁻¹)) :=
    (((U_rate a b 0).continuousAt.inv₀ (U_ne a b 0)).tendsto).mono_left nhdsWithin_le_nhds
  refine ⟨_, (cu.mul hL).congr fun η => ?_⟩
  rw [← mul_assoc, inv_mul_cancel₀ (U_ne a b η), one_mul]

/-- The tie that does not swing in the far past, written out. -/
noncomputable def G₂ (a b η : ℝ) : ℂ :=
  -(a ^ 2 * b ^ 2 / 2) * (1 / (a + b) + a * b / (a + b) ^ 3 - I * η * (1 + 2 * a * b / (a + b) ^ 2) - 2 * a * b * η ^ 2 / (a + b))
    / ((1 - I * (a * η)) ^ 2 * (1 - I * (b * η)) ^ 2)

theorem tie_is {a b : ℝ} (n : a + b ≠ 0) (t : ℝ) : Tied a b (G₂ a b) t := by
  intro η h
  have i : HasDerivAt (fun η : ℝ => (η : ℂ)) 1 η := ofRealCLM.hasDerivAt
  have n' : (a + b : ℂ) ≠ 0 := by exact_mod_cast n
  have h0 : (η : ℂ) ≠ 0 := by exact_mod_cast h.2.ne
  have ha := ne' a η
  have hb := ne' b η
  have za (k : ℝ) : HasDerivAt (fun η : ℝ => (1 - I * (k * η) : ℂ)) (-(I * (k * 1))) η := ((i.const_mul (k : ℂ)).const_mul I).const_sub 1
  have top := (((((i.const_mul I).mul_const (1 + 2 * a * b / (a + b) ^ 2 : ℂ)).const_sub (1 / (a + b) + a * b / (a + b) ^ 3 : ℂ)).fun_sub
    (((i.fun_pow 2).const_mul (2 * a * b : ℂ)).div_const (a + b : ℂ))).const_mul (-(a ^ 2 * b ^ 2 / 2) : ℂ))
  have d := top.fun_div (((za a).fun_pow 2).fun_mul ((za b).fun_pow 2)) (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hb))
  refine d.congr_deriv ?_
  rw [energy_is a h.2.ne, energy_is b h.2.ne]
  unfold still G₂
  generalize ea : (1 - I * (a * η) : ℂ) = x at ha ⊢
  generalize eb : (1 - I * (b * η) : ℂ) = y at hb ⊢
  push_cast
  field_simp
  subst ea eb
  obtain ⟨i2, i3, i4, i5, -⟩ := Logarithm.powers
  ring_nf
  simp only [i2, i3, i4, i5]
  ring

/-- **Different waves end up tied.** Relative to the product of the two mean squares, and in units of κ H², the squares of
    two amplitudes vary together by this amount at late times. It is positive. -/
theorem tie_ends {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) :
    Tendsto (fun η => -(G₂ a b η).re / ((still a η).re * (still b η).re)) (𝓝[<] 0) (𝓝 ((a ^ 2 + 3 * a * b + b ^ 2) / (2 * a * b * (a + b) ^ 3))) := by
  have n : (a + b : ℂ) ≠ 0 := by exact_mod_cast (add_pos a0 b0).ne'
  have c : ContinuousAt (fun η : ℝ => -(G₂ a b η).re * ((1 + (a * η) ^ 2) * (1 + (b * η) ^ 2)) / (a ^ 3 * b ^ 3)) 0 := by
    have g : ContinuousAt (G₂ a b) 0 := by
      unfold G₂
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero (pow_ne_zero 2 (ne' a 0)) (pow_ne_zero 2 (ne' b 0)))
    have := continuous_re.continuousAt.comp g
    exact ((this.neg).mul (by fun_prop)).div_const _
  have v : -(G₂ a b 0).re * ((1 + (a * 0) ^ 2) * (1 + (b * 0) ^ 2)) / (a ^ 3 * b ^ 3) = (a ^ 2 + 3 * a * b + b ^ 2) / (2 * a * b * (a + b) ^ 3) := by
    have e : G₂ a b 0 = ((-(a ^ 2 * b ^ 2 / 2) * (1 / (a + b) + a * b / (a + b) ^ 3) : ℝ) : ℂ) := by unfold G₂; push_cast; simp
    rw [e, ofReal_re]; field_simp; ring
  rw [← v]
  refine (c.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η h
  have p : (1 + (a * η) ^ 2 : ℝ) ≠ 0 := by positivity
  have q : (1 + (b * η) ^ 2 : ℝ) ≠ 0 := by positivity
  rw [still_re a (ne_of_lt h), still_re b (ne_of_lt h)]; field_simp

/-- The mean energy of the wave itself, in the units of `Calm`. At early times it is the 1/2 of an oscillator at rest. -/
noncomputable def mean (η : ℝ) : ℝ := 1 / 2 + 1 / (4 * η ^ 2)

theorem mean_is {η : ℝ} (h : η ≠ 0) : mean η = (η ^ 2 * normSq (Calm.still η) + 1 / η ^ 2) / (4 * (Calm.still η).re) := by
  have p : (1 + η ^ 2 : ℝ) ≠ 0 := by positivity
  have n : normSq (Calm.still η) = 1 / (η ^ 2 * (1 + η ^ 2)) := by
    unfold Calm.still
    rw [map_div₀, map_mul, normSq_neg, normSq_I, normSq_ofReal]
    have e : normSq (1 - I * η) = 1 + η ^ 2 := by simp [normSq_apply]; ring
    rw [e]; ring
  rw [n, Calm.still_re h]; unfold mean; field_simp; ring

/-- What the correction gains if this mean is counted with the background. -/
noncomputable def W₁ (η : ℝ) : ℂ := (-(1 / 4) + 3 / 4 * (I * η) - (I * η) ^ 2 + 1 / 2 * (I * η) ^ 3) / (1 - I * η) ^ 2

/-- **If the mean energy of the wave itself is counted with the background too, the correction is -1/2 at all times.**
    The square is then that of the energy minus its mean. -/
theorem counted {η : ℝ} (h : η ≠ 0) :
    HasDerivAt W₁ (-I * (2 * η ^ 2 * Calm.still η * W₁ η - η ^ 4 * Calm.energy η * mean η)) η ∧
    Logarithm.correction Calm.still Calm.G₀ (fun η => Calm.W₀ η + W₁ η) η = -(1 / 2) := by
  have h0 : (η : ℂ) ≠ 0 := by exact_mod_cast h
  have h1 := ne η
  constructor
  · have z : HasDerivAt (fun η : ℝ => I * (η : ℂ)) I η := by simpa using (ofRealCLM.hasDerivAt (x := η)).const_mul I
    have d := ((((z.const_mul (3 / 4)).const_add (-(1 / 4))).fun_sub (z.fun_pow 2)).fun_add ((z.fun_pow 3).const_mul (1 / 2))).fun_div ((z.const_sub 1).fun_pow 2) (pow_ne_zero 2 h1)
    refine d.congr_deriv ?_
    rw [Calm.energy_is h]; unfold Calm.still W₁ mean
    generalize hp : (1 - I * η : ℂ) = p at h1 ⊢
    push_cast
    field_simp
    subst hp
    obtain ⟨i2, i3, i4, -, -⟩ := Logarithm.powers
    ring_nf
    simp only [i2, i3, i4]
    ring
  · have p : (1 + η ^ 2 : ℝ) ≠ 0 := by positivity
    have h2 : (1 + I * η : ℂ) ≠ 0 := by have := ne (-η); push_cast at this; simpa using this
    have p' : (1 + η ^ 2 : ℂ) = (1 - I * η) * (1 + I * η) := by linear_combination ((η : ℂ) ^ 2) * I_sq
    have w : (W₁ η).re = -(1 / 4) / (1 + η ^ 2) := by
      have e : W₁ η = ((-(1 / 4) / (1 + η ^ 2) : ℝ) : ℂ) + (((1 / 4 * η + 1 / 2 * η ^ 3) / (1 + η ^ 2) : ℝ) : ℂ) * I := by
        unfold W₁; push_cast
        rw [div_mul_eq_mul_div _ _ I, ← add_div, p', div_eq_div_iff (pow_ne_zero 2 h1) (mul_ne_zero h1 h2)]
        obtain ⟨i2, i3, i4, i5, -⟩ := Logarithm.powers
        ring_nf
        simp only [i2, i3, i4, i5]
        ring
      rw [e, add_re, re_ofReal_mul, I_re, ofReal_re, mul_zero, add_zero]
    have s := Calm.steady h
    unfold Logarithm.correction at s ⊢
    rw [add_re, w, neg_add, add_div, add_sub_right_comm, s, Calm.still_re h]; field_simp; norm_num

#print axioms through_mean
#print axioms as_if_alone
#print axioms energy_is
#print axioms still_re
#print axioms tie_stops
#print axioms tie_is
#print axioms tie_ends
#print axioms mean_is
#print axioms counted
end Between
