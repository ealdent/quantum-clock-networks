import Movinginside

/- **In every state without time inside of a black hole, each wave with a sharp unit carries the content along its own story of Schrödinger's equation.**

`Timeinside` shows that there are states without time in which the content follows Schrödinger's equation. Against this one can say: the values on the edges of those states were chosen with the solution in hand, so the time was put in. Here the state is any solution of the equation without time. Nothing is asked of its values on the edges. But the wave and the story are still a part of the question. `Mixedinside` takes the stories from the state.

**What is asked of the state.** Take a known black hole in which the sphere shrinks. The momentum that belongs to `c` is `κ / q`, where the number `q` is the unit of length along the tube. In it the content would follow Schrödinger's equation and go through a story `φ` (`Course`, `courses`). At the size `s` of the sphere one asks: are the sizes of space in the wave of this black hole, and is the content at the place of the story that belongs to `s`? The amplitude for the answer yes is `found`.

**The theorem** (`kept`, `every`). For every solution `Ψ`, every `q ≠ 0` and every story, this amplitude is the same at every size `s` of the sphere, up to an error of at most `C B / κ`. `B` is the largest length of `Ψ`, and `C` depends neither on `κ` nor on `Ψ` (`Lasts`). So the part of the state that lies along the story is the same at every size of the sphere. What else the state contains can change, because new waves can enter through the edge `c = c₀`. At the same sizes of space different `q` show different times. For a body at rest the story is what the body does in the proper time of relativity (`every_shows_proper_time`).

**The proof.** The wave times the story solves the same equation without time, up to one term with the mixed slope of the story (`tale_c`). The energy is self-adjoint, so the state and the wave exchange no amplitude except through that term (`keptG`). Going from the slope of the state to the state itself costs two more terms of the same size (`by_parts`).

For `q > 0` the story belongs to the known black hole with `2 m = r + n / q ^ 2` (`unit`). For `q < 0` the sphere grows with time, which is the same solution run backward.

What this does not show. The story must stay away from the two edges `c₀` and `c₁`. The error is compared with the size of `Ψ`, so for a state that contains almost nothing of the story the theorem says little. The amplitude is not a chance, because the length of `Ψ` at one size of the sphere can change. The theorem does not prefer the sphere as the clock (`Otherclock`). That one asks for a wave with a sharp `q` is part of the question, not of the state. The energy `h` is taken from relativity. All limits on what the equation itself describes are those of `Anyinside`. -/
namespace Everyinside
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Timeinside Bodyinside Topology

section mixed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Two integrals may change places, in any direction. -/
theorem swap_all {g : ℝ → ℝ → E} (gc : Continuous fun p : ℝ × ℝ => g p.1 p.2) (a b c d : ℝ) : ∫ x in a..b, ∫ y in c..d, g x y = ∫ y in c..d, ∫ x in a..b, g x y := by
  have i : Integrable (Function.uncurry g) ((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc c d))) := by
    rw [Measure.prod_restrict]
    exact (gc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc, integral_smul]
  rw [integral_integral_swap i, smul_comm]

/-- The order of two slopes does not matter: if `f` has the slopes `fc` and `fs` and `fc` has the slope `g` in `s`, all continuous, then `fs` has the slope `g` in `c`. -/
theorem mixed {f fc fs g : ℝ → ℝ → E} (gc : Continuous fun p : ℝ × ℝ => g p.1 p.2) (fcc : Continuous fun p : ℝ × ℝ => fc p.1 p.2)
    (d1 : ∀ s c, HasDerivAt (f s) (fc s c) c) (d2 : ∀ s c, HasDerivAt (fun s => f s c) (fs s c) s) (d3 : ∀ s c, HasDerivAt (fun s => fc s c) (g s c) s) (s c : ℝ) :
    HasDerivAt (fun c => fs s c) (g s c) c := by
  have gs : ∀ s, Continuous (g s) := fun s => gc.comp (Continuous.prodMk_right s)
  have gs' : ∀ c, Continuous fun s => g s c := fun c => gc.comp (Continuous.prodMk_left c)
  have fs' : ∀ s, Continuous (fc s) := fun s => fcc.comp (Continuous.prodMk_right s)
  have ip : Continuous fun p : ℝ × ℝ => ∫ x in (0 : ℝ)..p.2, g p.1 x := intervalIntegral.continuous_parametric_primitive_of_continuous (f := g) gc
  have key : ∀ s c, f s c - f s 0 - (f 0 c - f 0 0) = ∫ t in (0 : ℝ)..s, ∫ x in (0 : ℝ)..c, g t x := fun s c => by
    have a : ∀ s, ∫ x in (0 : ℝ)..c, fc s x = f s c - f s 0 := fun s => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d1 s x) ((fs' s).intervalIntegrable _ _)
    have b : ∀ x, ∫ t in (0 : ℝ)..s, g t x = fc s x - fc 0 x := fun x => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d3 t x) ((gs' x).intervalIntegrable _ _)
    rw [← a s, ← a 0, ← intervalIntegral.integral_sub ((fs' s).intervalIntegrable _ _) ((fs' 0).intervalIntegrable _ _)]
    simp only [← b]
    exact (swap_all gc _ _ _ _).symm
  have e : ∀ c, fs s c = fs s 0 + ∫ x in (0 : ℝ)..c, g s x := fun c => by
    have l : HasDerivAt (fun s => f s c - f s 0 - (f 0 c - f 0 0)) (fs s c - fs s 0) s := ((d2 s c).sub (d2 s 0)).sub_const _
    have i : Continuous fun t => ∫ x in (0 : ℝ)..c, g t x := by
      have := ip.comp (Continuous.prodMk_left c)
      exact this
    have r : HasDerivAt (fun s => f s c - f s 0 - (f 0 c - f 0 0)) (∫ x in (0 : ℝ)..c, g s x) s := by
      simp only [key]
      exact intervalIntegral.integral_hasDerivAt_right (i.intervalIntegrable _ _) i.stronglyMeasurable.stronglyMeasurableAtFilter i.continuousAt
    rw [← l.unique r]
    abel
  have r : HasDerivAt (fun c => fs s 0 + ∫ x in (0 : ℝ)..c, g s x) (g s c) c :=
    (intervalIntegral.integral_hasDerivAt_right ((gs s).intervalIntegrable _ _) (gs s).stronglyMeasurable.stronglyMeasurableAtFilter (gs s).continuousAt).const_add _
  exact r.congr_of_eventuallyEq (Filter.Eventually.of_forall e)

end mixed

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **The story of a content in a known black hole, for any unit of length along the tube.** The known inside with the momentum `κ / q` has the paths `c = n + q ^ 2 * s`. Along each of them the content follows Schrödinger's equation with the energy `q h`. For `q > 0` this is the same black hole with another unit of length along the tube, and `q h` is the energy for the same pace. For `q < 0` the sphere grows. -/
structure Course (q : ℝ) (h : ℝ → ℝ → W →L[ℂ] W) (φ φc φs φcs : ℝ → ℝ → W) : Prop where
  whole : Continuous fun p : ℝ × ℝ => φ p.1 p.2
  wholec : Continuous fun p : ℝ × ℝ => φc p.1 p.2
  wholes : Continuous fun p : ℝ × ℝ => φs p.1 p.2
  wholecs : Continuous fun p : ℝ × ℝ => φcs p.1 p.2
  inc : ∀ s c, HasDerivAt (φ s) (φc s c) c
  ins : ∀ s c, HasDerivAt (fun s => φ s c) (φs s c) s
  incs : ∀ s c, HasDerivAt (fun s => φc s c) (φcs s c) s
  law : ∀ s c, φs s c + q ^ 2 • φc s c = -(Complex.I • q • h s c (φ s c))

/-- The quick turning of the two sizes of space for the momentum `κ / q`. -/
noncomputable def beat (κ q s c : ℝ) : ℂ := turn (κ * (c / q + q * s))

theorem beat_norm (κ q s c : ℝ) : ‖beat κ q s c‖ = 1 := turn_norm _

theorem beat_cont (κ q : ℝ) : Continuous fun p : ℝ × ℝ => beat κ q p.1 p.2 := (Lawstands.turn_cont κ).comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 / q + q * p.1)

theorem beat_c (κ q s c : ℝ) : HasDerivAt (fun c => beat κ q s c) (Complex.I * (κ / q : ℝ) * beat κ q s c) c := by
  have := HasDerivAt.scomp (g₁ := fun x : ℝ => turn (κ * x)) c (Anyroom.turn_moves κ (c / q + q * s)) (((hasDerivAt_id c).div_const q).add_const (q * s))
  refine this.congr_deriv ?_
  rw [Complex.real_smul, beat]
  push_cast
  ring

theorem beat_s (κ q s c : ℝ) : HasDerivAt (fun s => beat κ q s c) (Complex.I * (κ * q : ℝ) * beat κ q s c) s := by
  have := HasDerivAt.scomp (g₁ := fun x : ℝ => turn (κ * x)) s (Anyroom.turn_moves κ (c / q + q * s)) (((hasDerivAt_id s).const_mul q).const_add (c / q))
  refine this.congr_deriv ?_
  rw [Complex.real_smul, beat]
  push_cast
  ring

/-- The wave that belongs to a story: the quick turning times the story. -/
noncomputable def tale (κ q : ℝ) (φ : ℝ → ℝ → W) (s c : ℝ) : W := beat κ q s c • φ s c

/-- Its slope in `s`. -/
noncomputable def taleS (κ q : ℝ) (φ φs : ℝ → ℝ → W) (s c : ℝ) : W := beat κ q s c • ((Complex.I * (κ * q : ℝ)) • φ s c + φs s c)

omit [CompleteSpace W] in
theorem tale_s (κ q : ℝ) {h : ℝ → ℝ → W →L[ℂ] W} {φ φc φs φcs : ℝ → ℝ → W} (co : Course q h φ φc φs φcs) (s c : ℝ) : HasDerivAt (fun s => tale κ q φ s c) (taleS κ q φ φs s c) s := by
  refine ((beat_s κ q s c).smul (co.ins s c)).congr_deriv ?_
  unfold taleS
  module

/-- The wave solves the equation without time up to the mixed slope of the story. -/
theorem tale_c (κ : ℝ) {q : ℝ} (q0 : q ≠ 0) {h : ℝ → ℝ → W →L[ℂ] W} {φ φc φs φcs : ℝ → ℝ → W} (co : Course q h φ φc φs φcs) (s c : ℝ) :
    HasDerivAt (taleS κ q φ φs s) (-((κ : ℂ) • ((κ : ℂ) • tale κ q φ s c - h s c (tale κ q φ s c))) + beat κ q s c • φcs s c) c := by
  have m := mixed co.wholecs co.wholec co.inc co.ins co.incs s c
  refine ((beat_c κ q s c).smul (((co.inc s c).const_smul (Complex.I * ((κ * q : ℝ) : ℂ))).add m)).congr_deriv ?_
  have q0' : (q : ℂ) ≠ 0 := by exact_mod_cast q0
  have e : φs s c = -(Complex.I • (q : ℂ) • h s c (φ s c)) - ((q : ℂ) ^ 2) • φc s c := by
    have := eq_sub_of_add_eq (co.law s c)
    rw [this, ← Complex.coe_smul, ← Complex.coe_smul]
    push_cast
    rfl
  have i2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  show beat κ q s c • ((Complex.I * ((κ * q : ℝ) : ℂ)) • φc s c + φcs s c) + (Complex.I * ((κ / q : ℝ) : ℂ) * beat κ q s c) • ((Complex.I * ((κ * q : ℝ) : ℂ)) • φ s c + φs s c) = _
  rw [e]
  unfold tale
  rw [map_smul]
  push_cast
  have a : (Complex.I * (κ / q : ℂ) * beat κ q s c) • (Complex.I * (κ * q : ℂ)) • φ s c = -((κ : ℂ) * κ * beat κ q s c) • φ s c := by
    rw [smul_smul]
    congr 1
    field_simp
    linear_combination (κ : ℂ) ^ 2 * beat κ q s c * i2
  have b : (Complex.I * (κ / q : ℂ) * beat κ q s c) • (-(Complex.I • (q : ℂ) • h s c (φ s c)) - ((q : ℂ) ^ 2) • φc s c) = ((κ : ℂ) * beat κ q s c) • h s c (φ s c) - (Complex.I * (κ * q : ℂ) * beat κ q s c) • φc s c := by
    rw [smul_sub, smul_neg, smul_smul, smul_smul, smul_smul, ← neg_smul]
    congr 2
    · field_simp
      linear_combination -((κ : ℂ) * beat κ q s c) * i2
    · field_simp
  rw [smul_add (Complex.I * (κ / q : ℂ) * beat κ q s c), a, b]
  module

/-- **The amplitude to find a story at the size `s` of the sphere.** It is asked whether the sizes of space are in the wave and the content is in the state of the story. -/
noncomputable def found (κ q c₀ c₁ : ℝ) (φ Ψ : ℝ → ℝ → W) (s : ℝ) : ℂ := ∫ c in c₀..c₁, ⟪tale κ q φ s c, Ψ s c⟫_ℂ

/-- The same with the slope of the state. -/
noncomputable def foundG (κ q c₀ c₁ : ℝ) (φ G : ℝ → ℝ → W) (s : ℝ) : ℂ := ∫ c in c₀..c₁, ⟪tale κ q φ s c, G s c⟫_ℂ

/-- A complex number is small if all its turned real parts are small. -/
theorem small {w : ℂ} {B : ℝ} (B0 : 0 ≤ B) (h : ∀ z : ℂ, ‖z‖ = 1 → (z * w).re ≤ B) : ‖w‖ ≤ B := by
  rcases eq_or_ne w 0 with e | e
  · rw [e, norm_zero]
    exact B0
  · have n : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr e
    have k := h ((starRingEnd ℂ) w / ‖w‖) (by rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr e)])
    have e2 : (starRingEnd ℂ) w / ‖w‖ * w = (‖w‖ : ℂ) := by
      rw [div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      push_cast
      field_simp
    rwa [e2, Complex.ofReal_re] at k

theorem turned_slope {f f' : ℝ → ℂ} {x : ℝ} (z : ℂ) (d : HasDerivAt f (f' x) x) : HasDerivAt (fun x => (z * f x).re) ((z * f' x).re) x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (d.const_mul z)

/-- **In every state without time the amplitude of a story is the same at every size of the sphere**, here with the slope `G` of the state. Nothing is asked of the state `Ψ`. Only the story has to stay away from the two edges. -/
theorem keptG {κ q T c₀ c₁ : ℝ} (T0 : 0 ≤ T) (c01 : c₀ ≤ c₁) (q0 : q ≠ 0) {h : ℝ → ℝ → W →L[ℂ] W} (hc : Continuous fun p : ℝ × ℝ => h p.1 p.2) (self : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, adjoint (h s c) = h s c)
    {φ φc φs φcs Ψ G : ℝ → ℝ → W} (co : Course q h φ φc φs φcs) (so : Timeless κ h T c₀ c₁ Ψ G)
    (e₀ : ∀ s ∈ Icc 0 T, φ s c₀ = 0 ∧ φs s c₀ = 0) (e₁ : ∀ s ∈ Icc 0 T, φ s c₁ = 0 ∧ φs s c₁ = 0) :
    ‖foundG κ q c₀ c₁ φ G T - foundG κ q c₀ c₁ φ G 0‖ ≤ ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖φcs s c‖ * ‖Ψ s c‖ := by
  have tc : Continuous fun p : ℝ × ℝ => tale κ q φ p.1 p.2 := (beat_cont κ q).smul co.whole
  have tc' : Continuous fun p : ℝ × ℝ => taleS κ q φ φs p.1 p.2 := (beat_cont κ q).smul ((co.whole.const_smul (Complex.I * ((κ * q : ℝ) : ℂ))).add co.wholes)
  have hΨ : Continuous fun p : ℝ × ℝ => h p.1 p.2 (Ψ p.1 p.2) := hc.clm_apply so.whole
  have vc : Continuous fun p : ℝ × ℝ => -((κ : ℂ) • ((κ : ℂ) • Ψ p.1 p.2 - h p.1 p.2 (Ψ p.1 p.2))) := (((so.whole.const_smul (κ : ℂ)).sub hΨ).const_smul (κ : ℂ)).neg
  have hφ : Continuous fun p : ℝ × ℝ => h p.1 p.2 (tale κ q φ p.1 p.2) := hc.clm_apply tc
  have rc : Continuous fun p : ℝ × ℝ => -((κ : ℂ) • ((κ : ℂ) • tale κ q φ p.1 p.2 - h p.1 p.2 (tale κ q φ p.1 p.2))) + beat κ q p.1 p.2 • φcs p.1 p.2 :=
    (((tc.const_smul (κ : ℂ)).sub hφ).const_smul (κ : ℂ)).neg.add ((beat_cont κ q).smul co.wholecs)
  have row : ∀ s, Continuous fun c => ⟪tale κ q φ s c, G s c⟫_ℂ := fun s => by
    have := (tc.inner (𝕜 := ℂ) so.whole').comp (Continuous.prodMk_right s)
    exact this
  refine small (intervalIntegral.integral_nonneg T0 fun s _ => intervalIntegral.integral_nonneg c01 fun c _ => by positivity) fun z hz => ?_
  have key := outflow (T := T) (c₀ := c₀) (c₁ := c₁) (A := fun s c => (z * ⟪tale κ q φ s c, G s c⟫_ℂ).re)
    (A' := fun s c => (z * (⟪tale κ q φ s c, -((κ : ℂ) • ((κ : ℂ) • Ψ s c - h s c (Ψ s c)))⟫_ℂ + ⟪taleS κ q φ φs s c, G s c⟫_ℂ)).re)
    (B := fun s c => (z * -⟪taleS κ q φ φs s c, Ψ s c⟫_ℂ).re)
    (B' := fun s c => (z * -(⟪taleS κ q φ φs s c, G s c⟫_ℂ + ⟪-((κ : ℂ) • ((κ : ℂ) • tale κ q φ s c - h s c (tale κ q φ s c))) + beat κ q s c • φcs s c, Ψ s c⟫_ℂ)).re)
    (R := fun s c => ‖φcs s c‖ * ‖Ψ s c‖) T0 c01
    (Complex.continuous_re.comp (continuous_const.mul (tc.inner so.whole')))
    (Complex.continuous_re.comp (continuous_const.mul ((tc.inner vc).add (tc'.inner so.whole'))))
    (Complex.continuous_re.comp (continuous_const.mul (tc'.inner so.whole).neg))
    (Complex.continuous_re.comp (continuous_const.mul ((tc'.inner so.whole').add (rc.inner so.whole)).neg))
    (co.wholecs.norm.mul so.whole.norm)
    (fun s hs c hc => turned_slope (f' := fun s => ⟪tale κ q φ s c, -((κ : ℂ) • ((κ : ℂ) • Ψ s c - h s c (Ψ s c)))⟫_ℂ + ⟪taleS κ q φ φs s c, G s c⟫_ℂ) z ((tale_s κ q co s c).inner ℂ (so.inward s hs c hc)))
    (fun s hs c hc => turned_slope (f' := fun c => -(⟪taleS κ q φ φs s c, G s c⟫_ℂ + ⟪-((κ : ℂ) • ((κ : ℂ) • tale κ q φ s c - h s c (tale κ q φ s c))) + beat κ q s c • φcs s c, Ψ s c⟫_ℂ)) z ((tale_c κ q0 co s c).inner ℂ (so.along s (Ioo_subset_Icc_self hs) c hc)).neg)
    (fun s hs c hc => by
      have sw : ⟪h s c (tale κ q φ s c), Ψ s c⟫_ℂ = ⟪tale κ q φ s c, h s c (Ψ s c)⟫_ℂ := by
        rw [← adjoint_inner_right, self s hs c hc]
      have e : ⟪tale κ q φ s c, -((κ : ℂ) • ((κ : ℂ) • Ψ s c - h s c (Ψ s c)))⟫_ℂ + ⟪taleS κ q φ φs s c, G s c⟫_ℂ + -(⟪taleS κ q φ φs s c, G s c⟫_ℂ + ⟪-((κ : ℂ) • ((κ : ℂ) • tale κ q φ s c - h s c (tale κ q φ s c))) + beat κ q s c • φcs s c, Ψ s c⟫_ℂ) = -⟪beat κ q s c • φcs s c, Ψ s c⟫_ℂ := by
        rw [inner_add_left, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, sw, Complex.conj_ofReal]
        ring
      show (z * _).re + (z * _).re ≤ _
      rw [← Complex.add_re, ← mul_add, e]
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, hz, one_mul, norm_neg]
      refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
      rw [norm_smul, beat_norm, one_mul])
  have b : ∀ s ∈ Icc 0 T, (z * -⟪taleS κ q φ φs s c₁, Ψ s c₁⟫_ℂ).re - (z * -⟪taleS κ q φ φs s c₀, Ψ s c₀⟫_ℂ).re = 0 := fun s hs => by
    have v : ∀ c, φ s c = 0 ∧ φs s c = 0 → taleS κ q φ φs s c = 0 := fun c e => by rw [taleS, e.1, e.2, smul_zero, add_zero, smul_zero]
    rw [v _ (e₁ s hs), v _ (e₀ s hs), inner_zero_left, inner_zero_left]
    simp
  have b0 : ∫ s in (0 : ℝ)..T, ((z * -⟪taleS κ q φ φs s c₁, Ψ s c₁⟫_ℂ).re - (z * -⟪taleS κ q φ φs s c₀, Ψ s c₀⟫_ℂ).re) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => b s (by rwa [uIcc_of_le T0] at hs), intervalIntegral.integral_zero]
  rw [b0, add_zero] at key
  refine le_trans (le_of_eq ?_) key
  have re : ∀ s, (z * foundG κ q c₀ c₁ φ G s).re = ∫ c in c₀..c₁, (z * ⟪tale κ q φ s c, G s c⟫_ℂ).re := fun s => by
    rw [foundG, ← intervalIntegral.integral_const_mul]
    exact (Complex.reCLM.intervalIntegral_comp_comm ((continuous_const.mul (row s)).intervalIntegrable _ _)).symm
  have rr : ∀ s, IntervalIntegrable (fun c => (z * ⟪tale κ q φ s c, G s c⟫_ℂ).re) volume c₀ c₁ := fun s => by
    have := Complex.continuous_re.comp (continuous_const.mul (row s) : Continuous fun c => z * ⟪tale κ q φ s c, G s c⟫_ℂ)
    exact Continuous.intervalIntegrable this _ _
  rw [mul_sub, Complex.sub_re, re, re, ← intervalIntegral.integral_sub (rr T) (rr 0)]

omit [CompleteSpace W] in
/-- The amplitude with the slope of the state and the one with the state itself differ by the factor `i κ / q` and by a term that does not grow with `κ`. -/
theorem by_parts {κ q c₀ c₁ s : ℝ} (c01 : c₀ ≤ c₁) {φ φc Ψ G : ℝ → ℝ → W} (bt : Continuous fun p : ℝ × ℝ => beat κ q p.1 p.2) (φ0 : Continuous fun p : ℝ × ℝ => φ p.1 p.2)
    (Ψ0 : Continuous fun p : ℝ × ℝ => Ψ p.1 p.2) (G0 : Continuous fun p : ℝ × ℝ => G p.1 p.2) (φ1 : Continuous fun p : ℝ × ℝ => φc p.1 p.2)
    (inc : ∀ c, HasDerivAt (φ s) (φc s c) c) (along : ∀ c ∈ Ioo c₀ c₁, HasDerivAt (Ψ s) (G s c) c) (e₀ : φ s c₀ = 0) (e₁ : φ s c₁ = 0) :
    (Complex.I * (κ / q : ℝ)) * found κ q c₀ c₁ φ Ψ s = foundG κ q c₀ c₁ φ G s + ∫ c in c₀..c₁, ⟪beat κ q s c • φc s c, Ψ s c⟫_ℂ := by
  have tc : Continuous fun p : ℝ × ℝ => tale κ q φ p.1 p.2 := bt.smul φ0
  have bc : Continuous fun p : ℝ × ℝ => beat κ q p.1 p.2 • φc p.1 p.2 := bt.smul φ1
  have row : ∀ {f g : ℝ → ℝ → W}, (Continuous fun p : ℝ × ℝ => f p.1 p.2) → (Continuous fun p : ℝ × ℝ => g p.1 p.2) → Continuous fun c => ⟪f s c, g s c⟫_ℂ := fun hf hg => by
    have := (hf.inner (𝕜 := ℂ) hg).comp (Continuous.prodMk_right s)
    exact this
  have r1 := row tc Ψ0
  have r2 := row tc G0
  have r3 : Continuous fun c => ⟪beat κ q s c • φc s c, Ψ s c⟫_ℂ := by
    have := row (f := fun s c => beat κ q s c • φc s c) bc Ψ0
    exact this
  have r4 : Continuous fun c => (Complex.I * ((κ / q : ℝ) : ℂ)) * ⟪tale κ q φ s c, Ψ s c⟫_ℂ := continuous_const.mul r1
  have d : ∀ c ∈ Ioo c₀ c₁, HasDerivAt (fun c => ⟪tale κ q φ s c, Ψ s c⟫_ℂ) (⟪tale κ q φ s c, G s c⟫_ℂ + (⟪beat κ q s c • φc s c, Ψ s c⟫_ℂ - (Complex.I * (κ / q : ℝ)) * ⟪tale κ q φ s c, Ψ s c⟫_ℂ)) c := fun c hc => by
    refine (((beat_c κ q s c).smul (inc c)).inner ℂ (along c hc)).congr_deriv ?_
    show ⟪tale κ q φ s c, G s c⟫_ℂ + ⟪beat κ q s c • φc s c + (Complex.I * ((κ / q : ℝ) : ℂ) * beat κ q s c) • φ s c, Ψ s c⟫_ℂ = _
    rw [inner_add_left, mul_smul, inner_smul_left (beat κ q s c • φ s c), map_mul, Complex.conj_I, Complex.conj_ofReal, tale]
    ring
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le c01 r1.continuousOn d ((r2.add (r3.sub r4)).intervalIntegrable _ _)
  have z : ∀ c, φ s c = 0 → tale κ q φ s c = 0 := fun c e => by rw [tale, e, smul_zero]
  rw [z _ e₁, z _ e₀, inner_zero_left, inner_zero_left, sub_zero, intervalIntegral.integral_add (r2.intervalIntegrable _ _) ((r3.sub r4).intervalIntegrable _ _),
    intervalIntegral.integral_sub (r3.intervalIntegrable _ _) (r4.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at i
  rw [found, foundG]
  linear_combination -i

omit [CompleteSpace W] in
theorem rest_le {κ q c₀ c₁ s : ℝ} (c01 : c₀ ≤ c₁) {φc Ψ : ℝ → ℝ → W} (bt : Continuous fun p : ℝ × ℝ => beat κ q p.1 p.2)
    (Ψ0 : Continuous fun p : ℝ × ℝ => Ψ p.1 p.2) (φ1 : Continuous fun p : ℝ × ℝ => φc p.1 p.2) : ‖∫ c in c₀..c₁, ⟪beat κ q s c • φc s c, Ψ s c⟫_ℂ‖ ≤ ∫ c in c₀..c₁, ‖φc s c‖ * ‖Ψ s c‖ := by
  have n : Continuous fun c => ‖φc s c‖ * ‖Ψ s c‖ := by
    have := (φ1.norm.mul Ψ0.norm).comp (Continuous.prodMk_right s)
    exact this
  have r3 : Continuous fun c => ⟪beat κ q s c • φc s c, Ψ s c⟫_ℂ := by
    have := ((bt.smul φ1).inner (𝕜 := ℂ) Ψ0).comp (Continuous.prodMk_right s)
    exact this
  refine (intervalIntegral.norm_integral_le_integral_norm c01).trans (intervalIntegral.integral_mono_on c01 (r3.norm.intervalIntegrable _ _) (n.intervalIntegrable _ _) fun c _ => ?_)
  refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [norm_smul, beat_norm, one_mul]

/-- **In every state without time the amplitude of a story is the same at every size of the sphere.** `Ψ` is any solution of the equation without time on the rectangle. The error has the factor `|q| / κ`, and the other factors do not grow with `κ`. -/
theorem kept {κ q T c₀ c₁ : ℝ} (κ0 : 0 < κ) (T0 : 0 ≤ T) (c01 : c₀ ≤ c₁) (q0 : q ≠ 0) {h : ℝ → ℝ → W →L[ℂ] W} (hc : Continuous fun p : ℝ × ℝ => h p.1 p.2) (self : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, adjoint (h s c) = h s c)
    {φ φc φs φcs Ψ G : ℝ → ℝ → W} (co : Course q h φ φc φs φcs) (so : Timeless κ h T c₀ c₁ Ψ G)
    (e₀ : ∀ s ∈ Icc 0 T, φ s c₀ = 0 ∧ φs s c₀ = 0) (e₁ : ∀ s ∈ Icc 0 T, φ s c₁ = 0 ∧ φs s c₁ = 0) :
    ‖found κ q c₀ c₁ φ Ψ T - found κ q c₀ c₁ φ Ψ 0‖ ≤
      |q| / κ * ((∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖φcs s c‖ * ‖Ψ s c‖) + (∫ c in c₀..c₁, ‖φc T c‖ * ‖Ψ T c‖) + ∫ c in c₀..c₁, ‖φc 0 c‖ * ‖Ψ 0 c‖) := by
  have bt := beat_cont κ q
  have parts := fun s (hs : s ∈ Icc 0 T) => by_parts (κ := κ) (q := q) (s := s) c01 bt co.whole so.whole so.whole' co.wholec (fun c => co.inc s c) (so.along s hs) (e₀ s hs).1 (e₁ s hs).1
  have rest := fun s => rest_le (κ := κ) (q := q) (s := s) c01 bt so.whole co.wholec
  have k := keptG T0 c01 q0 hc self co so e₀ e₁
  have a : (Complex.I * (κ / q : ℝ)) * (found κ q c₀ c₁ φ Ψ T - found κ q c₀ c₁ φ Ψ 0) = (foundG κ q c₀ c₁ φ G T - foundG κ q c₀ c₁ φ G 0) + (∫ c in c₀..c₁, ⟪beat κ q T c • φc T c, Ψ T c⟫_ℂ) - ∫ c in c₀..c₁, ⟪beat κ q 0 c • φc 0 c, Ψ 0 c⟫_ℂ := by
    rw [mul_sub, parts T (right_mem_Icc.mpr T0), parts 0 (left_mem_Icc.mpr T0)]
    ring
  have n : ‖Complex.I * ((κ / q : ℝ) : ℂ)‖ = κ / |q| := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos κ0]
  have big : κ / |q| * ‖found κ q c₀ c₁ φ Ψ T - found κ q c₀ c₁ φ Ψ 0‖ ≤ (∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖φcs s c‖ * ‖Ψ s c‖) + (∫ c in c₀..c₁, ‖φc T c‖ * ‖Ψ T c‖) + ∫ c in c₀..c₁, ‖φc 0 c‖ * ‖Ψ 0 c‖ := by
    rw [← n, ← norm_mul, a]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add k (rest T))) (rest 0))
  have q1 : 0 < |q| := abs_pos.mpr q0
  calc ‖found κ q c₀ c₁ φ Ψ T - found κ q c₀ c₁ φ Ψ 0‖ = |q| / κ * (κ / |q| * ‖found κ q c₀ c₁ φ Ψ T - found κ q c₀ c₁ φ Ψ 0‖) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left big (by positivity)

/-- **Stories exist for every unit of length.** They start with any smooth family `ξ`, follow Schrödinger's equation with the energy `q h` along the paths `c = n + q ^ 2 * s`, and keep their length. -/
theorem courses {h h₁ h₂ : ℝ → ℝ → W →L[ℂ] W} (w : Within h h₁ h₂) {c₀ q : ℝ} (c0 : 0 < c₀) (q0 : q ≠ 0) {ξ ξ₁ ξ₂ : ℝ → W} (ξc : Continuous ξ₂) (dξ : ∀ c, HasDerivAt ξ (ξ₁ c) c) (dξ₁ : ∀ c, HasDerivAt ξ₁ (ξ₂ c) c) :
    ∃ φ φc φs φcs : ℝ → ℝ → W, Course q (fun s c => h s (bend c₀ c)) φ φc φs φcs ∧ (∀ c, φ 0 c = ξ c) ∧
      (∀ n s, c₀ ≤ n + q ^ 2 * s → HasDerivAt (fun s => φ s (n + q ^ 2 * s)) (-(Complex.I • q • h s (n + q ^ 2 * s) (φ s (n + q ^ 2 * s)))) s) ∧ ∀ n s, ‖φ s (n + q ^ 2 * s)‖ = ‖ξ n‖ := by
  have q2 : q ^ 2 ≠ 0 := pow_ne_zero 2 q0
  obtain ⟨a, a₁, a₂, d, d₁⟩ := w.content c0
  have m : Continuous fun p : ℝ × ℝ => (p.1, q ^ 2 * p.2) := by fun_prop
  have sc : ∀ c, HasDerivAt (fun c => q ^ 2 * c) (q ^ 2) c := fun c => by simpa using (hasDerivAt_id c).const_mul (q ^ 2)
  let k : ℝ → ℝ → W →L[ℂ] W := fun s c => q • h s (bend c₀ (q ^ 2 * c))
  let k₁ : ℝ → ℝ → W →L[ℂ] W := fun s c => q • q ^ 2 • bend₁ c₀ (q ^ 2 * c) • h₁ s (bend c₀ (q ^ 2 * c))
  let k₂ : ℝ → ℝ → W →L[ℂ] W := fun s c => q • q ^ 2 • q ^ 2 • (bend₁ c₀ (q ^ 2 * c) • (bend₁ c₀ (q ^ 2 * c) • h₂ s (bend c₀ (q ^ 2 * c))) + bend₂ c₀ (q ^ 2 * c) • h₁ s (bend c₀ (q ^ 2 * c)))
  have kc : Continuous fun p : ℝ × ℝ => k p.1 p.2 := by
    have := (a.comp m).const_smul q
    exact this
  have kc₁ : Continuous fun p : ℝ × ℝ => k₁ p.1 p.2 := by
    have := ((a₁.comp m).const_smul (q ^ 2)).const_smul q
    exact this
  have kc₂ : Continuous fun p : ℝ × ℝ => k₂ p.1 p.2 := by
    have := (((a₂.comp m).const_smul (q ^ 2)).const_smul (q ^ 2)).const_smul q
    exact this
  have dk : ∀ s c, HasDerivAt (k s) (k₁ s c) c := fun s c => by
    have := (HasDerivAt.scomp c (d s (q ^ 2 * c)) (sc c)).const_smul q
    exact this
  have dk₁ : ∀ s c, HasDerivAt (k₁ s) (k₂ s c) c := fun s c => by
    have := ((HasDerivAt.scomp c (d₁ s (q ^ 2 * c)) (sc c)).const_smul (q ^ 2)).const_smul q
    exact this
  have ξc' : Continuous fun c => q ^ 2 • q ^ 2 • ξ₂ (q ^ 2 * c) := ((ξc.comp (by fun_prop : Continuous fun c : ℝ => q ^ 2 * c)).const_smul (q ^ 2)).const_smul (q ^ 2)
  obtain ⟨φ, φc, φs, φcs, f, fc, fs, fcs, dc, ds, dcs, law, start⟩ := Smoothstory.there_is (ξ := fun c => ξ (q ^ 2 * c)) (ξ₁ := fun c => q ^ 2 • ξ₁ (q ^ 2 * c)) (ξ₂ := fun c => q ^ 2 • q ^ 2 • ξ₂ (q ^ 2 * c)) kc kc₁ kc₂ dk dk₁ ξc'
    (fun c => HasDerivAt.scomp c (dξ (q ^ 2 * c)) (sc c)) (fun c => (HasDerivAt.scomp c (dξ₁ (q ^ 2 * c)) (sc c)).const_smul (q ^ 2))
  have m' : Continuous fun p : ℝ × ℝ => (p.1, p.2 / q ^ 2) := by fun_prop
  have sc' : ∀ c, HasDerivAt (fun c => c / q ^ 2) (q ^ 2)⁻¹ c := fun c => by simpa [one_div] using (hasDerivAt_id c).div_const (q ^ 2)
  have path : ∀ n s, (n + q ^ 2 * s) / q ^ 2 = n / q ^ 2 + s := fun n s => by field_simp
  have back : ∀ c, q ^ 2 * (c / q ^ 2) = c := fun c => mul_div_cancel₀ c q2
  refine ⟨fun s c => φ s (c / q ^ 2), fun s c => (q ^ 2)⁻¹ • φc s (c / q ^ 2), fun s c => φs s (c / q ^ 2), fun s c => (q ^ 2)⁻¹ • φcs s (c / q ^ 2),
    ⟨f.comp m', (fc.comp m').const_smul _, fs.comp m', (fcs.comp m').const_smul _, fun s c => HasDerivAt.scomp c (dc s (c / q ^ 2)) (sc' c), fun s c => ds s _, fun s c => (dcs s _).const_smul _, fun s c => ?_⟩, fun c => ?_, fun n s hn => ?_, fun n s => ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ q2, one_smul, law, neg_smul]
    show -(Complex.I • q • h s (bend c₀ (q ^ 2 * (c / q ^ 2))) (φ s (c / q ^ 2))) = _
    rw [back]
  · show φ 0 (c / q ^ 2) = ξ c
    rw [start, back]
  · have l := (Smoothstory.along fc dc ds law start (n / q ^ 2)).1 s
    simp only [path]
    refine l.congr_deriv ?_
    rw [neg_smul]
    show -(Complex.I • q • h s (bend c₀ (q ^ 2 * (n / q ^ 2 + s))) (φ s (n / q ^ 2 + s))) = _
    rw [mul_add, back, bend_eq hn]
  · have l := Smoothstory.along_norm (h := k) (fun s c => by
      show adjoint (q • h s (bend c₀ (q ^ 2 * c))) = q • h s (bend c₀ (q ^ 2 * c))
      rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, w.self s _ (bend_pos c0 _)]) fc dc ds law start (n / q ^ 2) s
    simp only [path]
    rw [l, back]

/-- **The part of a state that lies along the story `φ` is kept.** Take any solution `Ψ` of the equation without time, and let `B` be its largest length on the rectangle. The amplitude to find `φ` in `Ψ` is the same at every size `t` of the sphere, up to an error of at most `C B / κ`. The number `C` depends neither on `κ` nor on `Ψ`. -/
def Lasts (h : ℝ → ℝ → W →L[ℂ] W) (T c₀ c₁ q : ℝ) (φ : ℝ → ℝ → W) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ κ, 0 < κ → ∀ Ψ G : ℝ → ℝ → W, Timeless κ h T c₀ c₁ Ψ G → ∀ B, (∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ‖Ψ s c‖ ≤ B) →
    ∀ t ∈ Icc 0 T, ‖found κ q c₀ c₁ φ Ψ t - found κ q c₀ c₁ φ Ψ 0‖ ≤ C * B / κ

/-- **In every state each wave with a sharp unit carries the content along its own story.** Take any content behind the horizon, any unit of length, and any smooth family `ξ` of starting states that is zero outside of a range of masses. There is a story `φ` that starts with `ξ` and follows Schrödinger's equation along the known black holes. In every state without time, the amplitude to find this story is the same at every size of the sphere, up to an error that is small like `1 / κ` (`Lasts`). -/
theorem every {h h₁ h₂ : ℝ → ℝ → W →L[ℂ] W} (w : Within h h₁ h₂) {T c₀ c₁ q n₀ n₁ : ℝ} (T0 : 0 ≤ T) (c0 : 0 < c₀) (q0 : q ≠ 0) (near : c₀ < n₀) (nn : n₀ ≤ n₁) (far : n₁ + q ^ 2 * T < c₁)
    {ξ ξ₁ ξ₂ : ℝ → W} (ξc : Continuous ξ₂) (dξ : ∀ c, HasDerivAt ξ (ξ₁ c) c) (dξ₁ : ∀ c, HasDerivAt ξ₁ (ξ₂ c) c) (low : ∀ n ≤ n₀, ξ n = 0) (high : ∀ n, n₁ ≤ n → ξ n = 0) :
    ∃ φ : ℝ → ℝ → W, (Continuous fun p : ℝ × ℝ => φ p.1 p.2) ∧ (∀ c, φ 0 c = ξ c) ∧
      (∀ n s, c₀ ≤ n + q ^ 2 * s → HasDerivAt (fun s => φ s (n + q ^ 2 * s)) (-(Complex.I • q • h s (n + q ^ 2 * s) (φ s (n + q ^ 2 * s)))) s) ∧ (∀ n s, ‖φ s (n + q ^ 2 * s)‖ = ‖ξ n‖) ∧
      Lasts h T c₀ c₁ q φ := by
  obtain ⟨φ, φc, φs, φcs, co, start, law, len⟩ := courses w c0 q0 ξc dξ dξ₁
  have q2 : 0 < q ^ 2 := by positivity
  have c01 : c₀ ≤ c₁ := by
    have : 0 ≤ q ^ 2 * T := by positivity
    linarith
  have len' : ∀ s c, ‖φ s c‖ = ‖ξ (c - q ^ 2 * s)‖ := fun s c => by rw [← len (c - q ^ 2 * s) s, sub_add_cancel]
  have zero : ∀ c s, (c - q ^ 2 * s < n₀ ∨ n₁ < c - q ^ 2 * s) → φ s c = 0 ∧ φs s c = 0 := fun c s hs => by
    have z : ∀ s, (c - q ^ 2 * s < n₀ ∨ n₁ < c - q ^ 2 * s) → φ s c = 0 := fun s hs => by
      rw [← norm_eq_zero, len']
      rcases hs with hs | hs
      · rw [low _ hs.le, norm_zero]
      · rw [high _ hs.le, norm_zero]
    have lin : Continuous fun s => c - q ^ 2 * s := by fun_prop
    have op : IsOpen {s | c - q ^ 2 * s < n₀ ∨ n₁ < c - q ^ 2 * s} := (isOpen_lt lin continuous_const).union (isOpen_lt continuous_const lin)
    have ev : (fun s => φ s c) =ᶠ[𝓝 s] fun _ => 0 := Filter.mem_of_superset (op.mem_nhds hs) fun s hs => z s hs
    exact ⟨z s hs, (co.ins s c).unique ((hasDerivAt_const s (0 : W)).congr_of_eventuallyEq ev)⟩
  have e₀ : ∀ s ∈ Icc 0 T, φ s c₀ = 0 ∧ φs s c₀ = 0 := fun s hs => zero _ _ (Or.inl (by
    have : 0 ≤ q ^ 2 * s := mul_nonneg q2.le hs.1
    linarith))
  have e₁ : ∀ s ∈ Icc 0 T, φ s c₁ = 0 ∧ φs s c₁ = 0 := fun s hs => zero _ _ (Or.inr (by
    have : q ^ 2 * s ≤ q ^ 2 * T := mul_le_mul_of_nonneg_left hs.2 q2.le
    linarith))
  have k : IsCompact (Icc 0 T ×ˢ Icc c₀ c₁) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := k.exists_bound_of_continuousOn co.wholecs.continuousOn
  obtain ⟨N, hN⟩ := k.exists_bound_of_continuousOn co.wholec.continuousOn
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, c₀) ⟨left_mem_Icc.mpr T0, left_mem_Icc.mpr c01⟩)
  have N0 : 0 ≤ N := (norm_nonneg _).trans (hN (0, c₀) ⟨left_mem_Icc.mpr T0, left_mem_Icc.mpr c01⟩)
  have l0 : 0 ≤ c₁ - c₀ := sub_nonneg.mpr c01
  refine ⟨φ, co.whole, start, law, len, |q| * ((c₁ - c₀) * (T * M + 2 * N)), by positivity, fun κ κ0 Ψ G so B hB t ht => ?_⟩
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (left_mem_Icc.mpr T0) c₀ (left_mem_Icc.mpr c01))
  have so' : Timeless κ (fun s c => h s (bend c₀ c)) t c₀ c₁ Ψ G := ⟨so.whole, so.whole', fun s hs => so.along s (sub hs), fun s hs c hc => (so.inward s ⟨hs.1, hs.2.trans_le ht.2⟩ c hc).congr_deriv (by rw [bend_eq hc.1.le])⟩
  have key := kept κ0 ht.1 c01 q0 (w.content c0).1 (fun s _ c _ => w.self s _ (bend_pos c0 c)) co so' (fun s hs => e₀ s (sub hs)) fun s hs => e₁ s (sub hs)
  have one : ∀ {f : ℝ → ℝ → W} {K : ℝ}, (∀ p ∈ Icc 0 T ×ˢ Icc c₀ c₁, ‖f p.1 p.2‖ ≤ K) → (Continuous fun p : ℝ × ℝ => f p.1 p.2) → 0 ≤ K → ∀ s ∈ Icc 0 T, ∫ c in c₀..c₁, ‖f s c‖ * ‖Ψ s c‖ ≤ (c₁ - c₀) * (K * B) := fun {f K} hf fc K0 s hs => by
    have n : Continuous fun c => ‖f s c‖ * ‖Ψ s c‖ := by
      have := (fc.norm.mul so.whole.norm).comp (Continuous.prodMk_right s)
      exact this
    refine (intervalIntegral.integral_mono_on c01 (n.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun c hc => mul_le_mul (hf (s, c) ⟨hs, hc⟩) (hB s hs c hc) (norm_nonneg _) K0).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have two : ∫ s in (0 : ℝ)..t, ∫ c in c₀..c₁, ‖φcs s c‖ * ‖Ψ s c‖ ≤ T * ((c₁ - c₀) * (M * B)) := by
    have inn : Continuous fun s => ∫ c in c₀..c₁, ‖φcs s c‖ * ‖Ψ s c‖ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun s c => ‖φcs s c‖ * ‖Ψ s c‖) (co.wholecs.norm.mul so.whole.norm) _ _
    refine (intervalIntegral.integral_mono_on ht.1 (inn.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun s hs => one hM co.wholecs M0 s (sub hs)).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    exact mul_le_mul_of_nonneg_right ht.2 (by positivity)
  have q1 : 0 ≤ |q| / κ := by positivity
  refine key.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add two (one hN co.wholec N0 t ht)) (one hN co.wholec N0 0 (left_mem_Icc.mpr T0))) q1).trans (le_of_eq ?_))
  field_simp
  ring

/-- The energy `q h` with the unit of length `q` is the energy of the same body in the known black hole with `2 m = r + n / q ^ 2`. -/
theorem unit {q : ℝ} (q0 : 0 < q) (r n s : ℝ) : q * pace r s (n + q ^ 2 * s) = pace r s (n / q ^ 2 + s) := by
  have q2 : 0 < q ^ 2 := by positivity
  have e : n + q ^ 2 * s = q ^ 2 * (n / q ^ 2 + s) := by field_simp
  rw [pace, pace, e, Real.sqrt_mul q2.le, Real.sqrt_sq q0.le]
  field_simp

omit [CompleteSpace W] in
/-- A body with no other energy. -/
theorem alone (r : ℝ) (H : W →L[ℂ] W) : load r H 0 = fun s c => pace r s c • H := by
  funext s c
  refine ContinuousLinearMap.ext fun x => ?_
  show (√(r - s) * (√c)⁻¹) • H x + ((r - s) * c⁻¹) • (0 : W) = (√(r - s) / √c) • H x
  rw [smul_zero, add_zero, div_eq_mul_inv]

/-- A story that follows the energy of a body at rest is what the body does by itself in proper time. -/
theorem by_itself {H : W →L[ℂ] W} (hH : adjoint H = H) {r q n : ℝ} (q0 : 0 < q) (n0 : 0 < n) {f y : ℝ → W} (start : f 0 = y 0)
    (law : ∀ s, 0 ≤ s → HasDerivAt f (-(Complex.I • q • pace r s (n + q ^ 2 * s) • H (f s))) s) (life : ∀ t, HasDerivAt y (-(Complex.I • H (y t))) t) {s : ℝ} (hs : 0 ≤ s) :
    f s = y (proper r (n / q ^ 2) s) := by
  have q2 : 0 < q ^ 2 := by positivity
  refine together (A := fun s => (q * pace r s (n + q ^ 2 * s)) • H) (y := f) (z := fun s => y (proper r (n / q ^ 2) s)) (T := s) (fun x _ => ?_) (fun x hx => ?_) (fun x hx => ?_) ?_ s (right_mem_Icc.mpr hs)
  · show adjoint ((q * pace r x (n + q ^ 2 * x)) • H) = (q * pace r x (n + q ^ 2 * x)) • H
    rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, hH]
  · refine (law x hx.1).congr_deriv ?_
    show -(Complex.I • q • pace r x (n + q ^ 2 * x) • H (f x)) = -(Complex.I • (q * pace r x (n + q ^ 2 * x)) • H (f x))
    rw [smul_smul q]
  · refine (HasDerivAt.scomp (g₁ := y) x (life _) (proper_moves (div_pos n0 q2) hx.1)).congr_deriv ?_
    show pace r x (n / q ^ 2 + x) • -(Complex.I • H (y (proper r (n / q ^ 2) x))) = -(Complex.I • ((q * pace r x (n + q ^ 2 * x)) • H (y (proper r (n / q ^ 2) x))))
    rw [unit q0, smul_neg, smul_comm]
  · show f 0 = y (proper r (n / q ^ 2) 0)
    rw [start, proper, intervalIntegral.integral_same]

/-- **In every state a body at rest shows the proper time of relativity.** The unit of length `q > 0` along the tube is any. The story of the body is what it does by itself in the proper time of the known black hole with `2 m = r + n / q ^ 2`. In every state without time the amplitude to find this story is the same at every size of the sphere, up to an error that is small like `1 / κ` (`Lasts`). -/
theorem every_shows_proper_time {H : W →L[ℂ] W} (hH : adjoint H = H) {r T c₀ c₁ q n₀ n₁ : ℝ} (T0 : 0 ≤ T) (c0 : 0 < c₀) (q0 : 0 < q) (near : c₀ < n₀) (nn : n₀ ≤ n₁) (far : n₁ + q ^ 2 * T < c₁)
    {ξ ξ₁ ξ₂ : ℝ → W} (ξc : Continuous ξ₂) (dξ : ∀ c, HasDerivAt ξ (ξ₁ c) c) (dξ₁ : ∀ c, HasDerivAt ξ₁ (ξ₂ c) c) (low : ∀ n ≤ n₀, ξ n = 0) (high : ∀ n, n₁ ≤ n → ξ n = 0)
    {y : ℝ → ℝ → W} (y0 : ∀ n, y n 0 = ξ n) (life : ∀ n t, HasDerivAt (y n) (-(Complex.I • H (y n t))) t) :
    ∃ φ : ℝ → ℝ → W, (∀ n, c₀ ≤ n → ∀ s, 0 ≤ s → φ s (n + q ^ 2 * s) = y n (proper r (n / q ^ 2) s)) ∧
      Lasts (fun s c => pace r s c • H) T c₀ c₁ q φ := by
  have w := Bodyinside.within r hH (K := 0) (map_zero _)
  obtain ⟨φ, -, start, law, -, rest⟩ := every w T0 c0 q0.ne' near nn far ξc dξ dξ₁ low high
  rw [alone] at law rest
  refine ⟨φ, fun n hn s hs => by_itself hH (f := fun s => φ s (n + q ^ 2 * s)) q0 (c0.trans_le hn) ?_ (fun x hx => law n x ?_) (life n) hs, rest⟩
  · show φ 0 (n + q ^ 2 * 0) = y n 0
    rw [mul_zero, add_zero, start, y0]
  · have : 0 ≤ q ^ 2 * x := mul_nonneg (by positivity) hx
    linarith

#print axioms swap_all
#print axioms mixed
#print axioms beat_norm
#print axioms beat_cont
#print axioms beat_c
#print axioms beat_s
#print axioms tale_s
#print axioms tale_c
#print axioms small
#print axioms turned_slope
#print axioms keptG
#print axioms by_parts
#print axioms rest_le
#print axioms kept
#print axioms courses
#print axioms every
#print axioms unit
#print axioms alone
#print axioms by_itself
#print axioms every_shows_proper_time
end Everyinside
