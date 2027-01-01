import Hush

/- **One gravitational wave.** f is its field and g its momentum, with f g - g f = i. Its energy is α g² + β f². It has no upper limit. The expansion makes α fall faster than β, and this file shows
   that it thins out the energy W = α g² + β f² + w for every state, also when W is weighed with the energy of the rest of the universe. -/
namespace Canonical
open Complex Set Fields Hush

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {f g R : Op E} {α β w : ℝ}

structure Pair (f g : Op E) : Prop where
  symf : f.IsSymmetric
  symg : g.IsSymmetric
  ccr : f * g - g * f = I • (1 : Op E)

theorem Pair.fg (h : Pair f g) : f * g = g * f + I • (1 : Op E) := by rw [← h.ccr]; abel

/-- What does not commute. -/
theorem Pair.swaps (h : Pair f g) : f * f * (g * g) + g * g * (f * f) = (2 : ℂ) • (f * (g * g) * f) - (2 : ℂ) • 1 ∧ f * f * (g * g) - g * g * (f * f) = (2 * I) • (f * g + g * f) ∧
    g * g * (f * g + g * f) - (f * g + g * f) * (g * g) = (-(4 * I)) • (g * g) ∧ f * f * (f * g + g * f) - (f * g + g * f) * (f * f) = (4 * I) • (f * f) := by
  have c := h.fg
  have e : (I * I : ℂ) = -1 := I_mul_I
  have a1 : f * (g * g) = g * g * f + (2 * I) • g := by
    calc _ = f * g * g := by noncomm_ring
      _ = g * (f * g) + I • g := by
        conv_lhs => rw [c, add_mul, smul_mul_assoc, one_mul, mul_assoc]
      _ = _ := by rw [c, mul_add, mul_smul_comm, mul_one, ← mul_assoc]; module
  have a2 : f * f * g = g * (f * f) + (2 * I) • f := by
    calc _ = f * (f * g) := by noncomm_ring
      _ = f * g * f + I • f := by rw [c, mul_add, mul_smul_comm, mul_one, ← mul_assoc, ← c]
      _ = _ := by rw [c, add_mul, smul_mul_assoc, one_mul, mul_assoc]; module
  have b1 : f * f * (g * g) = f * (g * g) * f + (2 * I) • (f * g) := by
    calc _ = f * (f * (g * g)) := by noncomm_ring
      _ = _ := by rw [a1, mul_add, mul_smul_comm, ← mul_assoc, ← a1, mul_assoc f]
  have b2 : g * g * (f * f) = f * (g * g) * f - (2 * I) • (g * f) := by
    rw [a1, add_mul, smul_mul_assoc]; noncomm_ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [b1, b2, c, smul_add, smul_smul, show (2 * I * I : ℂ) = -2 by rw [mul_assoc, e]; norm_num]; module
  · rw [b1, b2]; module
  · have c1 : g * g * f = f * (g * g) - (2 * I) • g := by rw [a1]; abel
    calc _ = g * g * f * g + g * (g * g * f) - f * (g * g) * g - g * (f * (g * g)) := by noncomm_ring
      _ = _ := by rw [c1, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; module
  · calc _ = f * (f * f * g) + f * f * g * f - f * (g * (f * f)) - g * (f * f) * f := by noncomm_ring
      _ = _ := by rw [a2, mul_add, add_mul, smul_mul_assoc, mul_smul_comm]; module

/-- Another energy that does not see this wave and is not negative. -/
structure Rest (f g R : Op E) : Prop where
  sym : R.IsSymmetric
  cf : Commute R f
  cg : Commute R g
  pos : ∀ u, 0 ≤ (inner ℂ u (R u)).re

theorem Rest.one : Rest f g 1 := ⟨fun _ _ => rfl, Commute.one_left _, Commute.one_left _, fun u => by simp [inner_self_eq_norm_sq_to_K]; norm_cast; positivity⟩

noncomputable def P (α : ℝ) (g : Op E) : Op E := (α : ℂ) • (g * g)
noncomputable def W (α β w : ℝ) (f g : Op E) : Op E := P α g + P β f + (w : ℂ) • 1

theorem at_ {A B : Op E} (h : A * B = B * A) (u : E) : A (B u) = B (A u) := congrArg (fun R : Op E => R u) h

theorem symW (h : Pair f g) : (W α β w f g).IsSymmetric := fun u v => by
  simp only [W, P, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_ofReal]
  rw [h.symg, h.symg, h.symf, h.symf]

/-- With the rest of the universe as a weight. -/
theorem weigh (h : Pair f g) (r : Rest f g R) (u : E) :
    (inner ℂ u (R (P α g u))).re = α * (inner ℂ (g u) (R (g u))).re ∧ (inner ℂ u (R (P β f u))).re = β * (inner ℂ (f u) (R (f u))).re ∧
      (inner ℂ (P β f u) (R (P α g u))).re = α * β * ((inner ℂ (g (f u)) (R (g (f u)))).re - (inner ℂ u (R u)).re) := by
  have Rg := fun u => at_ r.cg.eq u
  have Rf := fun u => at_ r.cf.eq u
  refine ⟨?_, ?_, ?_⟩
  · simp only [P, LinearMap.smul_apply, Module.End.mul_apply, map_smul, inner_smul_right, Rg]; rw [re_ofReal_mul, h.symg]
  · simp only [P, LinearMap.smul_apply, Module.End.mul_apply, map_smul, inner_smul_right, Rf]; rw [re_ofReal_mul, h.symf]
  · have e1 : (inner ℂ (f (f u)) (R (g (g u)))).re = (inner ℂ (g (f u)) (R (g (f u)))).re - (inner ℂ u (R u)).re := by
      have s1 := congrArg (fun A : Op E => inner ℂ u (R (A u))) h.swaps.1
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply, map_add, map_sub, map_smul, inner_add_right, inner_sub_right, inner_smul_right] at s1
      have t1 : inner ℂ u (R (f (f (g (g u))))) = inner ℂ (f (f u)) (R (g (g u))) := by rw [Rf, Rf, h.symf, h.symf]
      have t2 : inner ℂ u (R (g (g (f (f u))))) = (starRingEnd ℂ) (inner ℂ (f (f u)) (R (g (g u)))) := by rw [Rg, Rg, inner_conj_symm, ← h.symg, ← h.symg, r.sym]
      have t3 : inner ℂ u (R (f (g (g (f u))))) = inner ℂ (g (f u)) (R (g (f u))) := by rw [Rf, Rg, ← h.symf, ← h.symg]
      rw [t1, t2, t3] at s1
      have := congrArg re s1
      simp only [add_re, sub_re, conj_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at this
      linarith
    simp only [P, LinearMap.smul_apply, Module.End.mul_apply, map_smul, inner_smul_right, inner_smul_left, conj_ofReal]
    rw [← mul_assoc, ← ofReal_mul, re_ofReal_mul, e1]

theorem nonneg (h : Pair f g) (α0 : 0 ≤ α) (β0 : 0 ≤ β) (u : E) : 0 ≤ (inner ℂ u (P α g u)).re ∧ 0 ≤ (inner ℂ u (P β f u)).re := by
  have k := weigh h (α := α) (β := β) Rest.one u
  simp only [Module.End.one_apply] at k
  have p : ∀ v : E, 0 ≤ (inner ℂ v v).re := fun v => inner_self_nonneg (𝕜 := ℂ)
  rw [k.1, k.2.1]
  exact ⟨mul_nonneg α0 (p _), mul_nonneg β0 (p _)⟩

/-- **The expansion thins out the energy, whatever the rest of the universe does.** -/
theorem expand (h : Pair f g) (α0 : 0 ≤ α) (β0 : 0 ≤ β) (w0 : 0 ≤ w) (r : Rest f g R) (u : E) : -(α * β) * (inner ℂ u (R u)).re ≤ (inner ℂ (W α β w f g u) (R (P α g u))).re ∧ w ^ 2 * (inner ℂ u (R u)).re ≤ (inner ℂ (W α β w f g u) (R (W α β w f g u))).re := by
  obtain ⟨k1, k2, k3⟩ := weigh h (α := α) (β := β) r u
  have r1 := r.pos (P α g u)
  have r2 := r.pos (g (f u))
  have r3 := r.pos (g u)
  have r4 := r.pos (f u)
  have r5 := r.pos (P α g u + P β f u)
  have eW : W α β w f g u = P α g u + P β f u + (w : ℂ) • u := by simp [W]
  have flip : ∀ a b : E, (inner ℂ a (R b)).re = (inner ℂ b (R a)).re := fun a b => by rw [← r.sym]; exact inner_re_symm (𝕜 := ℂ) _ _
  constructor
  · rw [eW, inner_add_left, inner_add_left, inner_smul_left, conj_ofReal, add_re, add_re, re_ofReal_mul, k1, k3]
    have : 0 ≤ α * β * (inner ℂ (g (f u)) (R (g (f u)))).re := by positivity
    have : 0 ≤ w * (α * (inner ℂ (g u) (R (g u))).re) := by positivity
    linarith
  · have k4 : (inner ℂ u (R (P α g u + P β f u))).re = α * (inner ℂ (g u) (R (g u))).re + β * (inner ℂ (f u) (R (f u))).re := by rw [map_add, inner_add_right, add_re, k1, k2]
    rw [eW]
    generalize P α g u + P β f u = v at *
    have e : (inner ℂ (v + (w : ℂ) • u) (R (v + (w : ℂ) • u))).re = (inner ℂ v (R v)).re + 2 * w * (inner ℂ u (R v)).re + w ^ 2 * (inner ℂ u (R u)).re := by
      have l := flip v u
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_ofReal, add_re, re_ofReal_mul, l]; ring
    rw [e, k4]
    have : 0 ≤ 2 * w * (α * (inner ℂ (g u) (R (g u))).re + β * (inner ℂ (f u) (R (f u))).re) := by positivity
    linarith

theorem split (α β w : ℝ) (f g : Op E) (u : E) : W α β w f g u = P α g u + P β f u + (w : ℂ) • u := by simp [W]

/-- The same with the energy of the wave itself as the weight. -/
theorem alone (h : Pair f g) (α0 : 0 ≤ α) (β0 : 0 ≤ β) (w0 : 0 ≤ w) (u : E) : -(4 * (α * β)) * (inner ℂ u (W α β w f g u)).re ≤ (inner ℂ (W α β w f g u) (W α β w f g (P α g u))).re ∧
    w ^ 2 * (inner ℂ u (W α β w f g u)).re ≤ (inner ℂ (W α β w f g u) (W α β w f g (W α β w f g u))).re ∧ 0 ≤ (inner ℂ u (W α β w f g u)).re := by
  have sW := symW h (α := α) (β := β) (w := w)
  have re_uW : ∀ v : E, (inner ℂ v (W α β w f g v)).re = (inner ℂ v (P α g v)).re + (inner ℂ v (P β f v)).re + w * ‖v‖ ^ 2 := fun v => by
    rw [split, inner_add_right, inner_add_right, inner_smul_right, add_re, add_re, re_ofReal_mul, inner_self_eq_norm_sq_to_K]; norm_cast
  have n1 := nonneg h α0 β0 u
  have pos : 0 ≤ (inner ℂ u (W α β w f g u)).re := by rw [re_uW]; have := mul_nonneg w0 (sq_nonneg ‖u‖); linarith [n1.1, n1.2]
  refine ⟨?_, ?_, pos⟩
  · set D := f * g + g * f with hD
    obtain ⟨-, s2, s3, s4⟩ := h.swaps
    have sD : ∀ a b : E, inner ℂ (D a) b = inner ℂ a (D b) := fun a b => by
      simp only [hD, LinearMap.add_apply, Module.End.mul_apply, inner_add_left, inner_add_right]
      rw [h.symf, h.symg, h.symg, h.symf]; ring
    -- W P = P W + 2 i α β D
    have e1 : W α β w f g (P α g u) = P α g (W α β w f g u) + (2 * I * (α * β) : ℂ) • D u := by
      have : W α β w f g * P α g = P α g * W α β w f g + (2 * I * (α * β) : ℂ) • D := by
        unfold W P
        calc _ = ((α : ℂ) • (g * g)) * ((α : ℂ) • (g * g) + (β : ℂ) • (f * f) + (w : ℂ) • 1) + (α * β : ℂ) • (f * f * (g * g) - g * g * (f * f)) := by
              simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, smul_sub]; module
          _ = _ := by rw [s2, smul_smul]; congr 2; ring
      exact congrArg (fun R : Op E => R u) this
    have e2 : W α β w f g (D u) = D (W α β w f g u) + ((-(4 * I) : ℂ) • P α g u + (4 * I : ℂ) • P β f u) := by
      have : W α β w f g * D = D * W α β w f g + ((-(4 * I) : ℂ) • P α g + (4 * I : ℂ) • P β f) := by
        unfold W P
        calc _ = D * ((α : ℂ) • (g * g) + (β : ℂ) • (f * f) + (w : ℂ) • 1) + ((α : ℂ) • (g * g * D - D * (g * g)) + (β : ℂ) • (f * f * D - D * (f * f))) := by
              simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub]; module
          _ = _ := by rw [s3, s4]; module
      exact congrArg (fun R : Op E => R u) this
    have t1 := (nonneg h α0 β0 (W α β w f g u)).1
    -- the mean of i D between W u and u
    have t2 : (inner ℂ (W α β w f g u) (I • D u)).re = 2 * ((inner ℂ u (P α g u)).re - (inner ℂ u (P β f u)).re) := by
      have a1 : inner ℂ (W α β w f g u) (D u) = inner ℂ u (D (W α β w f g u)) + (-(4 * I) * inner ℂ u (P α g u) + 4 * I * inner ℂ u (P β f u)) := by
        rw [sW, e2, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
      have a2 : inner ℂ u (D (W α β w f g u)) = (starRingEnd ℂ) (inner ℂ (W α β w f g u) (D u)) := by rw [inner_conj_symm, sD]
      have b1 : (inner ℂ u (P α g u)).im = 0 := by
        have : (starRingEnd ℂ) (inner ℂ u (P α g u)) = inner ℂ u (P α g u) := by
          rw [inner_conj_symm]; simp only [P, LinearMap.smul_apply, Module.End.mul_apply, inner_smul_left, inner_smul_right, conj_ofReal]; rw [h.symg, h.symg]
        exact conj_eq_iff_im.mp this
      have b2 : (inner ℂ u (P β f u)).im = 0 := by
        have : (starRingEnd ℂ) (inner ℂ u (P β f u)) = inner ℂ u (P β f u) := by
          rw [inner_conj_symm]; simp only [P, LinearMap.smul_apply, Module.End.mul_apply, inner_smul_left, inner_smul_right, conj_ofReal]; rw [h.symf, h.symf]
        exact conj_eq_iff_im.mp this
      rw [a2] at a1
      have k := congrArg im a1
      simp only [add_im, conj_im, neg_im, neg_re, mul_im, mul_re, I_re, I_im, re_ofNat, im_ofNat, b1, b2] at k
      rw [inner_smul_right, mul_re, I_re, I_im]
      linarith
    have e3 : (inner ℂ (W α β w f g u) (W α β w f g (P α g u))).re = (inner ℂ (W α β w f g u) (P α g (W α β w f g u))).re + 2 * (α * β) * (inner ℂ (W α β w f g u) (I • D u)).re := by
      rw [e1, inner_add_right, add_re, show (2 * I * (α * β) : ℂ) • D u = ((2 * (α * β) : ℝ) : ℂ) • (I • D u) by rw [smul_smul]; push_cast; congr 1; ring, inner_smul_right, re_ofReal_mul]
    rw [e3, t2, re_uW]
    have ab : 0 ≤ α * β := mul_nonneg α0 β0
    have := mul_nonneg ab n1.1
    have := mul_nonneg ab (mul_nonneg w0 (sq_nonneg ‖u‖))
    nlinarith
  · have n2 := nonneg h α0 β0 (W α β w f g u)
    rw [re_uW (W α β w f g u)]
    have m : w * (inner ℂ u (W α β w f g u)).re ≤ ‖W α β w f g u‖ ^ 2 := by
      have k := expand h α0 β0 w0 (Rest.one (f := f) (g := g)) u
      have q : ‖W α β w f g u‖ ^ 2 = ‖P α g u + P β f u‖ ^ 2 + w * ((inner ℂ u (P α g u)).re + (inner ℂ u (P β f u)).re) + w * (inner ℂ u (W α β w f g u)).re := by
        rw [re_uW, split, @norm_add_sq ℂ, inner_smul_right, norm_smul, norm_real, Real.norm_of_nonneg w0]
        have : (inner ℂ (P α g u + P β f u) u).re = (inner ℂ u (P α g u)).re + (inner ℂ u (P β f u)).re := by rw [← add_re, ← inner_add_right]; exact inner_re_symm (𝕜 := ℂ) _ _
        change _ + 2 * (w * _ : ℂ).re + _ = _
        rw [re_ofReal_mul, this]; ring
      have := mul_nonneg w0 (add_nonneg n1.1 n1.2)
      rw [q]; nlinarith [sq_nonneg ‖P α g u + P β f u‖]
    have := mul_le_mul_of_nonneg_left m w0
    nlinarith [n2.1, n2.2]

theorem size_sq (h : Pair f g) (u : E) : ‖W α β w f g u‖ ^ 2 = ‖P α g u‖ ^ 2 + ‖P β f u‖ ^ 2 + 2 * (inner ℂ (P β f u) (P α g u)).re + 2 * w * ((inner ℂ u (P α g u)).re + (inner ℂ u (P β f u)).re) + w ^ 2 * ‖u‖ ^ 2 := by
  have c : ∀ a b : E, (inner ℂ a b).re = (inner ℂ b a).re := fun a b => inner_re_symm (𝕜 := ℂ) a b
  have n : ∀ v : E, ‖v‖ ^ 2 = (inner ℂ v v).re := fun v => by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have := h.symf
  rw [n, n, n, n, split]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_ofReal, add_re, re_ofReal_mul]
  rw [c (P α g u) (P β f u), c (P α g u) u, c (P β f u) u]; ring

/-- The kinetic energy, the potential energy and the constant are each smaller than the whole. -/
theorem parts (h : Pair f g) (α0 : 0 ≤ α) (β0 : 0 ≤ β) (w0 : 0 ≤ w) (l : 2 * (α * β) ≤ w ^ 2) (u : E) : ‖P α g u‖ ≤ ‖W α β w f g u‖ ∧ ‖P β f u‖ ≤ ‖W α β w f g u‖ ∧ w * ‖u‖ ≤ ‖W α β w f g u‖ := by
  have k := (weigh h (α := α) (β := β) Rest.one u).2.2
  simp only [Module.End.one_apply] at k
  have p : 0 ≤ (inner ℂ (g (f u)) (g (f u))).re := inner_self_nonneg (𝕜 := ℂ)
  have n : (inner ℂ u u).re = ‖u‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  obtain ⟨n1, n2⟩ := nonneg h α0 β0 u
  have e := size_sq h (α := α) (β := β) (w := w) u
  have q : 0 ≤ 2 * w * ((inner ℂ u (P α g u)).re + (inner ℂ u (P β f u)).re) := by positivity
  have ab := mul_nonneg α0 β0
  have low : -(α * β) * ‖u‖ ^ 2 ≤ (inner ℂ (P β f u) (P α g u)).re := by rw [k, n]; nlinarith [mul_nonneg ab p]
  have u2 := mul_le_mul_of_nonneg_right l (sq_nonneg ‖u‖)
  refine ⟨?_, ?_, ?_⟩
  · refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2; nlinarith [sq_nonneg ‖P β f u‖]
  · refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2; nlinarith [sq_nonneg ‖P α g u‖]
  · refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    have s2 : 0 ≤ ‖P α g u‖ ^ 2 + ‖P β f u‖ ^ 2 + 2 * (inner ℂ (P β f u) (P α g u)).re := by
      have := sq_nonneg ‖P β f u + P α g u‖
      rw [@norm_add_sq ℂ] at this
      change 0 ≤ _ + 2 * (inner ℂ (P β f u) (P α g u)).re + _ at this
      linarith
    rw [e, mul_pow]; linarith

/-- The mean of a positive energy between two states. -/
theorem means_le {a b w X c : ℝ} (w0 : 0 < w) (c0 : 0 ≤ c) (a0 : 0 ≤ a) (l : w ^ 2 * a ≤ b) (h : -(c * a) ≤ X) : -X ≤ c / w * (Real.sqrt b * Real.sqrt a) := by
  have h1 : w * Real.sqrt a ≤ Real.sqrt b := by
    rw [show w * Real.sqrt a = Real.sqrt (w ^ 2 * a) by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq w0.le]]
    exact Real.sqrt_le_sqrt l
  have h2 : w * a ≤ Real.sqrt b * Real.sqrt a := by
    calc _ = w * Real.sqrt a * Real.sqrt a := by rw [mul_assoc, Real.mul_self_sqrt a0]
      _ ≤ _ := by gcongr
  calc _ ≤ c * a := by linarith
    _ = c / w * (w * a) := by field_simp
    _ ≤ _ := by gcongr

/-- **The expansion thins out the energy of a wave.** R is the energy of all the rest. Neither energy has a bound. -/
theorem thins (h : Pair f g) (α0 : 0 ≤ α) (β0 : 0 ≤ β) (w0 : 0 < w) (r : Rest f g R) {A : Op E} (eA : A = R + W α β w f g) (u : E) :
    -(inner ℂ (A (W α β w f g u)) (P α g u)).re ≤ 4 * (α * β) / w * (Real.sqrt (inner ℂ (W α β w f g u) (A (W α β w f g u))).re * Real.sqrt (inner ℂ u (A u)).re) := by
  obtain ⟨r1, r2⟩ := expand h α0 β0 w0.le r u
  obtain ⟨s1, s2, s3⟩ := alone h α0 β0 w0.le u
  have ab := mul_nonneg α0 β0
  have r3 := mul_nonneg ab (r.pos u)
  have sA : (inner ℂ (A (W α β w f g u)) (P α g u)).re = (inner ℂ (W α β w f g u) (R (P α g u))).re + (inner ℂ (W α β w f g u) (W α β w f g (P α g u))).re := by
    rw [eA, LinearMap.add_apply, inner_add_left, r.sym, symW h (W α β w f g u) (P α g u), add_re]
  have e : ∀ v, (inner ℂ v (A v)).re = (inner ℂ v (R v)).re + (inner ℂ v (W α β w f g v)).re := fun v => by rw [eA, LinearMap.add_apply, inner_add_right, add_re]
  refine means_le w0 (by positivity) ?_ ?_ ?_
  · rw [e]; linarith [r.pos u]
  · rw [e, e]; linarith
  · rw [e, sA]; linarith

theorem thins₁ (h : Pair f g) (α0 : 0 ≤ α) (β0 : 0 ≤ β) (w0 : 0 < w) (u : E) : -(inner ℂ (W α β w f g u) (P α g u)).re ≤ α * β / w * (‖W α β w f g u‖ * ‖u‖) := by
  obtain ⟨r1, r2⟩ := expand h α0 β0 w0.le Rest.one u
  simp only [Module.End.one_apply] at r1 r2
  have n : ∀ v : E, (inner ℂ v v).re = ‖v‖ ^ 2 := fun v => by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [n] at r1 r2; rw [n] at r2
  have := means_le (c := α * β) (X := (inner ℂ (W α β w f g u) (P α g u)).re) w0 (mul_nonneg α0 β0) (sq_nonneg _) r2 (by linarith)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this

#print axioms Pair.swaps
#print axioms weigh
#print axioms expand
#print axioms alone
#print axioms parts
#print axioms thins
end Canonical
