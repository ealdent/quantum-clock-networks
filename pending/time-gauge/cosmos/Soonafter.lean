import Fieldwide
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/- **What is not there at one size of space is hardly there soon after.**

A state `Ψ(a, f)` of a universe with one size `a` and `n` fields obeys `K⁻² (-Ψ_aa + ∑ Ψ_xx) = V Ψ + 2 K⁻¹ E Ψ`, with a positive potential `V` and a bounded energy `E` of the other matter. `Z` is a bounded question about the other matter. At the size `a₀` it has the answer zero for the state and for its slope in the size.

**What is proved.**
1. `seen_holds`: `Z Ψ` obeys the same equation with `V` alone, and with the source `2 K⁻¹ Z E Ψ`.
2. `soon`: the energy that such a source brings within the distance `T` of the size `a₀` is at most a fixed number times `T²`. The square comes from stretching the variables to a range of length one.
3. `hardly`: at each size within `d` of `a₀`, what `Z` sees in the ball of fields with the radius `s` is at most `A ‖Z‖² d² J`. Here `J` bounds the state at every size within `d` of `a₀`, in the ball with the radius `s + 3`. `A` does not depend on `d`, on `K`, on the state or on `Z`.
4. `thin`: a slab of sizes holds at least a fixed part of its thickness times what there is at the size `a₀`. This is `Fieldwide.slices` with numbers that do not depend on the slab.

**What this does not show.** The distance `d` is at most 1, and the number `A` is not computed. In `thin` the number `K` has to be large enough for the slab. The potential is positive in the whole range of sizes. -/
namespace Soonafter
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Fieldenergy Fieldslopes Fieldbalance Fieldlocal Fieldheld Strongweak Fieldflow Fieldwide

variable {n : ℕ}

/-! ### The energy soon after a size at which there is nothing -/

section
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {α β m C κ : ℝ} {B B₀ : (Fin (n + 1) → ℝ) → W →L[ℝ] W} {φ : (Fin (n + 1) → ℝ) → W} {φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W}

/-- The slope of a function of stretched variables. -/
theorem stretch {N : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {e : Fin N → ℝ} {g g' : (Fin N → ℝ) → X} (T : ℝ) (d : Slope e g g') : Slope e (fun q => g (T • q)) fun q => T • g' (T • q) := fun q => by
  have l : HasDerivAt (fun t : ℝ => T * t) T 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul T
  have h : HasDerivAt (fun t : ℝ => g (T • q + t • e)) (g' (T • q)) (T * 0) := by rw [mul_zero]; exact d (T • q)
  have := h.scomp (0 : ℝ) l
  refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  show g (T • (q + t • e)) = g (T • q + (T * t) • e)
  rw [smul_add, smul_smul]

/-- A state in stretched variables has two slopes. -/
theorem twice_stretch (T : ℝ) (t : Twice φ φ₁ φ₂) : Twice (fun q => φ (T • q)) (fun i q => T • φ₁ i (T • q)) fun i j q => T ^ 2 • φ₂ i j (T • q) where
  cont := t.cont.comp (by fun_prop)
  cont₁ i := ((t.cont₁ i).comp (by fun_prop)).const_smul T
  cont₂ i j := ((t.cont₂ i j).comp (by fun_prop)).const_smul (T ^ 2)
  slope i := stretch T (t.slope i)
  slope₁ i j q := by
    have := (stretch T (t.slope₁ i j) q).const_smul T
    rwa [smul_smul, ← sq] at this

/-- The conditions on the potential in stretched variables. The slope has one factor more. -/
theorem firm_stretch {T : ℝ} (T0 : 0 < T) (F : Firm α β m C B B₀) : Firm (α / T) (β / T) m (T * C) (fun q => B (T • q)) fun q => T • B₀ (T • q) := by
  have s : ∀ q : Fin (n + 1) → ℝ, q 0 ∈ Icc (α / T) (β / T) → (T • q) 0 ∈ Icc α β := fun q hq => by
    have h1 := (div_le_iff₀' T0).mp hq.1
    have h2 := (le_div_iff₀' T0).mp hq.2
    exact ⟨h1, h2⟩
  refine ⟨F.low, mul_nonneg T0.le F.grow, F.cont.comp (by fun_prop), (F.cont₀.comp (by fun_prop)).const_smul T, stretch T F.slope, fun q hq => F.even _ (s q hq), fun q hq => F.pos _ (s q hq), fun q hq u => ?_⟩
  have := mul_le_mul_of_nonneg_left (F.rate _ (s q hq) u) T0.le
  rw [ContinuousLinearMap.smul_apply, inner_smul_right, abs_mul, abs_of_pos T0, mul_assoc]
  exact this

/-- The conditions hold in a smaller range of sizes too. -/
theorem firm_less {α' β' : ℝ} (hα : α ≤ α') (hβ : β' ≤ β) (F : Firm α β m C B B₀) : Firm α' β' m C B B₀ :=
  have s : ∀ q : Fin (n + 1) → ℝ, q 0 ∈ Icc α' β' → q 0 ∈ Icc α β := fun _ hq => ⟨hα.trans hq.1, hq.2.trans hβ⟩
  ⟨F.low, F.grow, F.cont, F.cont₀, F.slope, fun q hq => F.even q (s q hq), fun q hq => F.pos q (s q hq), fun q hq => F.rate q (s q hq)⟩

/-- The weight of a ball in stretched variables. -/
theorem bump_stretch {T : ℝ} (T0 : 0 < T) (r : ℝ) (f : Fin n → ℝ) : bump (r / T) f = T⁻¹ ^ 4 * bump r (T • f) := by
  have e : (r / T) ^ 2 - ∑ x, f x ^ 2 = T⁻¹ ^ 2 * (r ^ 2 - ∑ x, (T • f) x ^ 2) := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    field_simp
  have z : (0 : ℝ) = T⁻¹ ^ 2 * 0 := by simp
  rw [bump, bump, e, z, ← mul_max_of_nonneg _ _ (by positivity), ← z]
  ring

/-- A sum over a ball in stretched variables. The factor is the same for all functions. -/
theorem sum_stretch {T : ℝ} (T0 : 0 < T) (ρ : ℝ) : ∃ c, 0 < c ∧ ∀ (r : ℝ) (g : (Fin n → ℝ) → ℝ), ∫ f in disc n (ρ / T), bump (r / T) f * g (T • f) = c * ∫ f in disc n ρ, bump r f * g f := by
  refine ⟨T⁻¹ ^ 4 * (T ^ Module.finrank ℝ (Fin n → ℝ))⁻¹, by positivity, fun r g => ?_⟩
  let u : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := (Homeomorph.smulOfNeZero T T0.ne').toMeasurableEquiv
  have e : disc n (ρ / T) = u ⁻¹' disc n ρ := by
    ext f
    show ∑ x, f x ^ 2 ≤ (ρ / T) ^ 2 ↔ ∑ x, (T • f) x ^ 2 ≤ ρ ^ 2
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [div_pow, le_div_iff₀' (by positivity)]
  have h : ∫ f in disc n (ρ / T), bump r (T • f) * g (T • f) = (T ^ Module.finrank ℝ (Fin n → ℝ))⁻¹ * ∫ f in disc n ρ, bump r f * g f := by
    have a := setIntegral_map_equiv (μ := (volume : Measure (Fin n → ℝ))) u (fun f => bump r f * g f) (disc n ρ)
    rw [← e] at a
    refine a.symm.trans ?_
    have b : Measure.map u (volume : Measure (Fin n → ℝ)) = ENNReal.ofReal |(T ^ Module.finrank ℝ (Fin n → ℝ))⁻¹| • volume := Measure.map_addHaar_smul (volume : Measure (Fin n → ℝ)) T0.ne'
    rw [b, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity), smul_eq_mul]
  simp only [bump_stretch T0, mul_assoc]
  rw [integral_const_mul, h]

/-- **The energy soon after a size at which there is nothing.** At the size `a₀` the state and its slopes are zero. All that is there later comes from the source. Then the energy in a ball, at any size of the range, is at most the square of the length of the range times what the source brings at one size. -/
theorem soon (F : Firm α β m C B B₀) (κ0 : 0 < κ) (t : Twice φ φ₁ φ₂) {S : (Fin (n + 1) → ℝ) → W} (cS : Continuous S) (h : ∀ q, q 0 ∈ Icc α β → Holds κ B φ φ₂ (S q) q) (lt : α < β) {a₀ a ρ D : ℝ} (h₀ : a₀ ∈ Icc α β) (ha : a ∈ Icc α β) (big : β - α ≤ ρ) (D0 : 0 ≤ D)
    (source : ∀ b ∈ Icc α β, κ⁻¹ ^ 2 * ∫ f in disc n ρ, bump (ρ - |b - a₀|) f * ‖S (join b f)‖ ^ 2 ≤ D) (none : ∀ f, φ (join a₀ f) = 0 ∧ ∀ i, φ₁ i (join a₀ f) = 0) :
    ∫ f in disc n ρ, bump (ρ - |a - a₀|) f * dens κ B φ φ₁ (join a f) ≤ Real.exp ((β - α) * C + 1) * ((β - α) ^ 2 * D) := by
  obtain ⟨T, hT⟩ : ∃ T, T = β - α := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; linarith
  rw [← hT] at big ⊢
  obtain ⟨c, c0, sum⟩ := sum_stretch (n := n) T0 ρ
  have j : ∀ (b : ℝ) (f : Fin n → ℝ), T • join (b / T) f = join b (T • f) := fun b f => by
    funext i
    refine Fin.cases ?_ (fun x => ?_) i
    · show T * (b / T) = b
      field_simp
    · rfl
  have dist : ∀ b, |b / T - a₀ / T| = |b - a₀| / T := fun b => by rw [← sub_div, abs_div, abs_of_pos T0]
  have m : ∀ b ∈ Icc α β, b / T ∈ Icc (α / T) (β / T) := fun b hb => ⟨div_le_div_of_nonneg_right hb.1 T0.le, div_le_div_of_nonneg_right hb.2 T0.le⟩
  have den : ∀ q, dens (κ / T) (fun q => B (T • q)) (fun q => φ (T • q)) (fun i q => T • φ₁ i (T • q)) q = dens κ B φ φ₁ (T • q) := fun q => by
    simp only [dens, norm_smul, mul_pow, ← Finset.mul_sum, Real.norm_eq_abs, sq_abs]
    field_simp
  have p := pass (firm_stretch T0 F) (div_pos κ0 T0) (twice_stretch T t) (S := fun q => S (T • q)) (cS.comp (by fun_prop)) (fun q hq => by
      have hq' : (T • q) 0 ∈ Icc α β := ⟨(div_le_iff₀' T0).mp hq.1, (le_div_iff₀' T0).mp hq.2⟩
      have := h _ hq'
      unfold Holds at this ⊢
      rw [← this, ← Finset.smul_sum, ← smul_sub, smul_smul]
      congr 1
      field_simp) (m _ h₀) (m _ ha) (ρ := ρ / T) (D := c * (T ^ 2 * D)) (by
        rw [dist]
        exact div_le_div_of_nonneg_right ((apart h₀ ha).trans (hT ▸ big)) T0.le) (by positivity) fun b hb _ => by
      have hb' : T * b ∈ Icc α β := ⟨(div_le_iff₀' T0).mp hb.1, (le_div_iff₀' T0).mp hb.2⟩
      have e : b = T * b / T := by field_simp
      rw [e, dist, ← sub_div]
      simp only [j]
      rw [sum (ρ - |T * b - a₀|) fun f => ‖S (join (T * b) f)‖ ^ 2]
      have := mul_le_mul_of_nonneg_left (source _ hb') (by positivity : 0 ≤ c * T ^ 2)
      refine (le_of_eq ?_).trans (this.trans (le_of_eq (by ring)))
      field_simp
  rw [dist, ← sub_div] at p
  simp only [den, j] at p
  have z : ∀ f, dens κ B φ φ₁ (join a₀ f) = 0 := fun f => by simp [dens, none f]
  rw [sum (ρ - |a - a₀|) fun f => dens κ B φ φ₁ (join a f)] at p
  simp only [z, mul_zero, integral_zero, zero_add] at p
  have u : (T * C + 1) * (β / T - α / T) = T * C + 1 := by
    rw [← sub_div, ← hT, div_self T0.ne', mul_one]
  rw [u] at p
  refine le_of_mul_le_mul_left (p.trans (le_of_eq ?_)) c0
  ring
end

/-! ### What the state does not contain at one size -/

section
variable {W W' : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup W'] [InnerProductSpace ℂ W']

/-- What a question `Z` sees of a state has two slopes, if the state has. -/
theorem seen_twice {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W} (Z : W →L[ℂ] W') :
    letI := InnerProductSpace.complexToReal (G := W)
    letI := InnerProductSpace.complexToReal (G := W')
    Twice Ψ Ψ₁ Ψ₂ → Twice (fun q => Z (Ψ q)) (fun i q => Z (Ψ₁ i q)) fun i j q => Z (Ψ₂ i j q) := by
  letI := InnerProductSpace.complexToReal (G := W)
  letI := InnerProductSpace.complexToReal (G := W')
  intro t
  exact ⟨Z.continuous.comp t.cont, fun i => Z.continuous.comp (t.cont₁ i), fun i j => Z.continuous.comp (t.cont₂ i j), fun i q => (Z.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) (t.slope i q), fun i j q => (Z.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) (t.slope₁ i j q)⟩

/-- **The equation of what a question sees.** `Z Ψ` obeys the equation with the potential alone, and the energy of the content gives a source: `K⁻² (∑ Z Ψ_xx - Z Ψ_aa) = V Z Ψ + 2 K⁻¹ Z E Ψ`. -/
theorem seen_holds {K : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W}
    (so : Solves univ K (flat n) 0 0 0 0 V E Ψ Ψ₁ Ψ₂) (Z : W →L[ℂ] W') (q : Fin (n + 1) → ℝ) :
    letI := InnerProductSpace.complexToReal (G := W')
    Holds K⁻¹ (both K⁻¹ V 0) (fun q => Z (Ψ q)) (fun i j q => Z (Ψ₂ i j q)) ((2 * K⁻¹) • Z (E q (Ψ q))) q := by
  letI := InnerProductSpace.complexToReal (G := W)
  letI := InnerProductSpace.complexToReal (G := W')
  have h : K⁻¹ ^ 2 • (∑ x : Fin n, Ψ₂ x.succ x.succ q - Ψ₂ 0 0 q) = V q • Ψ q + (2 * K⁻¹) • E q (Ψ q) + 0 := state_holds so q
  have h' := congrArg Z h
  show K⁻¹ ^ 2 • (∑ x : Fin n, Z (Ψ₂ x.succ x.succ q) - Z (Ψ₂ 0 0 q)) = V q • Z (Ψ q) + (2 * K⁻¹) • (0 : W') + (2 * K⁻¹) • Z (E q (Ψ q))
  simp only [← Complex.coe_smul, add_zero, smul_zero] at h' ⊢
  rw [map_smul, map_add, map_smul, map_smul, map_sub, map_sum] at h'
  exact h'

/-- **What is not in the content at one size is hardly in it soon after.** The potential is positive between the sizes `α` and `β` (`Fieldflow.Tame`). Let `Z` be any bounded question about the content with the answer zero for the state and for its slope in the size, at the size `a₀` and for all fields. At every size `a` within `d` of `a₀`, what `Z` sees of the state in the ball of fields with the radius `s`, squared and added up, is at most `A ‖Z‖² d²` times `J`. Here `J` is any bound for the state itself in the ball with the radius `s + 3` at the sizes within `d` of `a₀`. The numbers `A` and `K₀` do not depend on `K`, on `d`, on the state or on `Z`. -/
theorem hardly {α β v C s : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (T : Tame α β v C V E) (C0 : 0 ≤ C) (s0 : 0 ≤ s) :
    ∃ A K₀ : ℝ, 0 ≤ A ∧ 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ (Ψ : (Fin (n + 1) → ℝ) → W) (Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W), Solves univ K (flat n) 0 0 0 0 V E Ψ Ψ₁ Ψ₂ →
      ∀ a₀ d : ℝ, 0 < d → d ≤ 1 → α ≤ a₀ - d → a₀ + d ≤ β → ∀ Z : W →L[ℂ] W', (∀ f, Z (Ψ (join a₀ f)) = 0 ∧ Z (Ψ₁ 0 (join a₀ f)) = 0) →
        ∀ J, (∀ b ∈ Icc (a₀ - d) (a₀ + d), ∫ f in disc n (s + 3), ‖Ψ (join b f)‖ ^ 2 ≤ J) → ∀ a ∈ Icc (a₀ - d) (a₀ + d), ∫ f in disc n s, ‖Z (Ψ (join a f))‖ ^ 2 ≤ A * ‖Z‖ ^ 2 * d ^ 2 * J := by
  letI := InnerProductSpace.complexToReal (G := W)
  letI := InnerProductSpace.complexToReal (G := W')
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = s + 3 := ⟨_, rfl⟩
  have ρ0 : 0 ≤ ρ := by linarith
  obtain ⟨e, he⟩ := (box_compact (n := n) α β ρ).exists_bound_of_continuousOn T.smoothE.continuous.continuousOn
  have v0 := T.low
  rw [← hρ]
  refine ⟨(v / 2)⁻¹ * (Real.exp (2 * (2 * C + 1) + 1) * (4 * (4 * ρ ^ 4 * e ^ 2))), max 1 (4 * C), by positivity, le_max_left _ _, fun K hK Ψ Ψ₁ Ψ₂ so a₀ d d0 d1 hα hβ Z zero J hJ a ha => ?_⟩
  have K1 : 1 ≤ K := (le_max_left _ _).trans hK
  have K0 : 0 < K := by linarith
  have κ0 := inv_pos.mpr K0
  have small : 4 * K⁻¹ * C ≤ 1 := by rw [mul_right_comm, ← div_eq_mul_inv, div_le_one K0]; exact (le_max_right _ _).trans hK
  have T' : Tame (W := W') α β v C V 0 := by
    have z : ∀ q, fderiv ℝ (0 : (Fin (n + 1) → ℝ) → W' →L[ℂ] W') q = 0 := fun q => fderiv_const_apply 0
    have V0 : ∀ q, q 0 ∈ Icc α β → 0 ≤ C * V q := fun q hq => mul_nonneg C0 (v0.le.trans (T.pos q hq))
    exact ⟨v0, T.smoothV, contDiff_const, fun q _ u w => by simp, T.pos, T.rateV, fun q hq => by simpa using V0 q hq, fun q hq => by simpa [z] using V0 q hq⟩
  have F := firm_less hα hβ (T'.firm C0 κ0 small)
  have t := state_twice so
  have cΨ := t.cont
  have cE := T.smoothE.continuous
  have h₀ : a₀ ∈ Icc (a₀ - d) (a₀ + d) := ⟨by linarith, by linarith⟩
  have len : a₀ + d - (a₀ - d) = 2 * d := by ring
  have fits : ∀ {g : (Fin n → ℝ) → ℝ} (r : ℝ), Continuous g → IntegrableOn g (disc n r) := fun r h => h.continuousOn.integrableOn_compact (disc_compact r)
  have J0 : 0 ≤ J := (integral_nonneg fun _ => sq_nonneg _).trans (hJ a₀ h₀)
  have near : ∀ b ∈ Icc (a₀ - d) (a₀ + d), |b - a₀| ≤ d := fun b hb => abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have main := soon F κ0 (seen_twice Z t) (S := fun q => (2 * K⁻¹) • Z (E q (Ψ q))) (by fun_prop) (fun q _ => seen_holds so Z q) (by linarith) (ρ := ρ) (D := 4 * ρ ^ 4 * e ^ 2 * ‖Z‖ ^ 2 * J) h₀ ha (by linarith) (by positivity) (fun b hb => by
      have r1 : ∀ f ∈ disc n ρ, bump (ρ - |b - a₀|) f * ‖(2 * K⁻¹) • Z (E (join b f) (Ψ (join b f)))‖ ^ 2 ≤ K⁻¹ ^ 2 * (4 * ρ ^ 4 * e ^ 2 * ‖Z‖ ^ 2) * ‖Ψ (join b f)‖ ^ 2 := fun f hf => by
        have i : join b f ∈ Fieldflow.box n α β ρ := ⟨⟨hα.trans hb.1, hb.2.trans hβ⟩, fun x => disc_each ρ0 hf x⟩
        have n1 : ‖Z (E (join b f) (Ψ (join b f)))‖ ≤ ‖Z‖ * (e * ‖Ψ (join b f)‖) := (Z.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((E (join b f)).le_of_opNorm_le (he _ i) _) (norm_nonneg _))
        have n2 := pow_le_pow_left₀ (norm_nonneg _) n1 2
        have b1 : bump (ρ - |b - a₀|) f ≤ ρ ^ 4 := (bump_up f).trans (pow_le_pow_left₀ (by linarith [near b hb]) (by linarith [abs_nonneg (b - a₀)]) 4)
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        refine (mul_le_mul b1 (mul_le_mul_of_nonneg_left n2 (sq_nonneg _)) (by positivity) (by positivity)).trans (le_of_eq (by ring))
      have r2 := setIntegral_mono_on (fits ρ (by fun_prop)) (fits ρ (by fun_prop)) (disc_compact (n := n) ρ).measurableSet r1
      rw [integral_const_mul] at r2
      have r3 := mul_le_mul_of_nonneg_left (r2.trans (mul_le_mul_of_nonneg_left (hJ b hb) (by positivity))) (by positivity : 0 ≤ K⁻¹⁻¹ ^ 2)
      refine r3.trans (le_of_eq ?_)
      field_simp) (fun f => ⟨(zero f).1, fun i => by
        refine Fin.cases (zero f).2 (fun x => ?_) i
        have sl : HasDerivAt (fun t : ℝ => Z (Ψ (join a₀ (f + t • along x)))) (Z (Ψ₁ x.succ (join a₀ f))) 0 := by simpa only [join_place] using (seen_twice Z t).slope x.succ (join a₀ f)
        simp only [fun f => (zero f).1] at sl
        exact sl.unique (hasDerivAt_const _ _)⟩)
  rw [len] at main
  have cD : Continuous (dens K⁻¹ (both K⁻¹ V (0 : (Fin (n + 1) → ℝ) → W' →L[ℂ] W')) (fun q => Z (Ψ q)) fun i q => Z (Ψ₁ i q)) := dens_cont F.cont (seen_twice Z t).cont (seen_twice Z t).cont₁
  have low := low_sum (n := n) s0 zero_le_one (R := ρ - |a - a₀|) (ρ := ρ) (by linarith [near a ha]) (by linarith [abs_nonneg (a - a₀)]) (G := fun f => dens K⁻¹ (both K⁻¹ V (0 : (Fin (n + 1) → ℝ) → W' →L[ℂ] W')) (fun q => Z (Ψ q)) (fun i q => Z (Ψ₁ i q)) (join a f)) (by fun_prop) fun f => dens_low F _ _ (q := join a f) ha
  rw [one_pow, one_mul] at low
  have w : ∫ f in disc n s, ‖Z (Ψ (join a f))‖ ^ 2 ≤ (v / 2)⁻¹ * ∫ f in disc n s, dens K⁻¹ (both K⁻¹ V (0 : (Fin (n + 1) → ℝ) → W' →L[ℂ] W')) (fun q => Z (Ψ q)) (fun i q => Z (Ψ₁ i q)) (join a f) := by
    rw [← integral_const_mul]
    exact integral_mono (fits s (by fun_prop)) ((fits s (by fun_prop)).const_mul _) fun f => weight_le F K⁻¹ (φ := fun q => Z (Ψ q)) (fun i q => Z (Ψ₁ i q)) (q := join a f) ha
  refine (w.trans (mul_le_mul_of_nonneg_left (low.trans main) (by positivity))).trans ?_
  have ex : Real.exp (2 * d * (2 * C + 1) + 1) ≤ Real.exp (2 * (2 * C + 1) + 1) := Real.exp_le_exp.mpr (by nlinarith)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ex (by positivity)) (by positivity)).trans (le_of_eq ?_)
  ring
end

/-! ### A thin slab of sizes -/

section
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {α β m C : ℝ}

/-- **From three bounds to the lower bound of the state, for a slab of any thickness.** This is `Fieldheld.closing`, with a number `L` that does not depend on the sizes `α'` and `β'`. How small `κ` has to be does depend on them. -/
theorem closing_thin {r b U Y A : ℝ} (m0 : 0 < m) (r0 : 0 ≤ r) (b0 : 0 ≤ b) (U0 : 0 ≤ U) (Y0 : 0 < Y) (A0 : 0 ≤ A) : ∃ L : ℝ, 0 ≤ L ∧ ∀ α' β' : ℝ, α ≤ α' → α' < β' → β' ≤ β → ∃ κ₁ : ℝ, 0 < κ₁ ∧
    ∀ (κ : ℝ) (B B₀ : (Fin (n + 1) → ℝ) → W →L[ℝ] W) (φ : (Fin (n + 1) → ℝ) → W) (φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W), 0 < κ → κ ≤ κ₁ → Firm α β m C B B₀ → Twice φ φ₁ φ₂ →
      (∀ q, q 0 ∈ Icc α β → Holds κ B φ φ₂ 0 q) → (∀ a ∈ Icc α β, ∀ f ∈ disc n r, ∀ u, ⟪u, B (join a f) u⟫_ℝ ≤ b * ‖u‖ ^ 2) → ∀ e : ℝ, 0 ≤ e →
      (∀ a ∈ Icc α β, ∫ f in disc n r, dens κ B φ φ₁ (join a f) ≤ U * e) → (∀ a ∈ Icc α β, e ≤ Y * ∫ f in disc n r, bump r f * dens κ B φ φ₁ (join a f)) →
      (∀ a ∈ Icc α β, ∑ x : Fin n, ∫ f in disc n r, second κ B φ₁ φ₂ x (join a f) ≤ A * e) → (β' - α') * e ≤ L * ∫ a in α'..β', ∫ f in disc n r, ‖φ (join a f)‖ ^ 2 := by
  obtain ⟨l, hl⟩ : ∃ l, l = 4 * Y * (r ^ 4 * A) + 1 := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; positivity
  have small : l⁻¹ * (r ^ 4 * A) ≤ Y⁻¹ / 4 := by
    rw [← div_eq_inv_mul, div_le_div_iff₀ l0 (by norm_num), hl, mul_add, mul_one, show Y⁻¹ * (4 * Y * (r ^ 4 * A)) = r ^ 4 * A * 4 by field_simp]
    linarith [inv_pos.mpr Y0]
  obtain ⟨Z₁, h₁⟩ : ∃ Z₁, Z₁ = 4 * r ^ 3 * (n * m⁻¹ + 1) * U := ⟨_, rfl⟩
  obtain ⟨Z₂, h₂⟩ : ∃ Z₂, Z₂ = r ^ 4 * (1 + m⁻¹) * U := ⟨_, rfl⟩
  have z₁ : 0 ≤ Z₁ := by rw [h₁]; positivity
  have z₂ : 0 ≤ Z₂ := by rw [h₂]; positivity
  refine ⟨2 * (r ^ 4 * (n * l + 2 * b)) * Y, by positivity, fun α' β' hα w hβ => ?_⟩
  have w0 : 0 < β' - α' := sub_pos.mpr w
  have μ0 : 0 < min 1 (β' - α') := lt_min one_pos w0
  refine ⟨Y⁻¹ * min 1 (β' - α') / (16 * (Z₁ + Z₂ + 1)), by positivity, fun κ B B₀ φ φ₁ φ₂ κ0 κ1 F t h top e e0 up low sec => ?_⟩
  rw [le_div_iff₀ (by positivity)] at κ1
  have Yi := inv_pos.mpr Y0
  have k₁ : κ * Z₁ ≤ Y⁻¹ / 16 := by
    have := mul_le_mul_of_nonneg_left (min_le_left 1 (β' - α')) Yi.le
    nlinarith [mul_nonneg κ0.le z₂]
  have k₂ : κ * Z₂ ≤ (β' - α') * Y⁻¹ / 16 := by
    have := mul_le_mul_of_nonneg_left (min_le_right 1 (β' - α')) Yi.le
    nlinarith [mul_nonneg κ0.le z₁]
  have sub : ∀ a ∈ Icc α' β', a ∈ Icc α β := fun a ha => ⟨hα.trans ha.1, ha.2.trans hβ⟩
  have bal : ∀ a ∈ Icc α' β', Y⁻¹ * e * (5 / 8) ≤ (∫ f in disc n r, bump r f * flux₁ κ φ φ₁ φ₂ (join a f)) + r ^ 4 * (n * l + 2 * b) * ∫ f in disc n r, ‖φ (join a f)‖ ^ 2 := fun a ha => by
    have b1 := weighed F κ0 t r0 l0 b0 (sub a ha) (fun f => h _ (sub a ha)) (top a (sub a ha))
    have b2 := mul_le_mul_of_nonneg_left (sec a (sub a ha)) (by positivity : 0 ≤ r ^ 4 * l⁻¹)
    have b3 := mul_le_mul_of_nonneg_right small e0
    have b4 := mul_le_mul_of_nonneg_left (up a (sub a ha)) (by positivity : 0 ≤ κ * (4 * r ^ 3 * (n * m⁻¹ + 1)))
    have b5 := mul_le_mul_of_nonneg_right k₁ e0
    have b6 : Y⁻¹ * e ≤ ∫ f in disc n r, bump r f * dens κ B φ φ₁ (join a f) := (inv_mul_le_iff₀ Y0).mpr (low a (sub a ha))
    rw [h₁] at b5
    linarith [mul_nonneg Yi.le e0]
  have en : ∀ a ∈ Icc α β, |∫ f in disc n r, bump r f * flux κ φ φ₁ (join a f)| ≤ (β' - α') * Y⁻¹ / 16 * e := fun a ha => by
    have s1 := ends (r := r) F κ0 t ha
    have s2 := mul_le_mul_of_nonneg_left (up a ha) (by positivity : 0 ≤ κ * (r ^ 4 * (1 + m⁻¹)))
    have s3 := mul_le_mul_of_nonneg_right k₂ e0
    rw [h₂] at s3
    linarith
  have sum := through t w.le bal (en α' (sub _ ⟨le_rfl, w.le⟩)) (en β' (sub _ ⟨w.le, le_rfl⟩))
  have half : (β' - α') * Y⁻¹ * e ≤ 2 * (r ^ 4 * (n * l + 2 * b)) * ∫ a in α'..β', ∫ f in disc n r, ‖φ (join a f)‖ ^ 2 := by linarith
  have := mul_le_mul_of_nonneg_left half Y0.le
  calc (β' - α') * e = Y * ((β' - α') * Y⁻¹ * e) := by field_simp
    _ ≤ _ := this
    _ = _ := by ring
end

section
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **The state in a thin slab of sizes.** This is `Fieldwide.slices` with numbers that do not depend on the slab. Let `e` be the state with its slopes at the size `a₀` below the field `R₀`. Between any two sizes `α'` and `β'` of the range there is at least `(β' - α') e / L` of the state, if `K` is large enough for this slab. And at each size there is at most `U' e` of the state with its slopes in the ball with the radius `√n r₂`. -/
theorem thin [CompleteSpace W] {α β a₀ R₀ r₂ R₁ P Θ v C : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (T : Tame α β v C V E) (h₀ : a₀ ∈ Icc α β) (R0 : 0 ≤ R₀) (Θ0 : 0 ≤ Θ) (r0 : 0 ≤ r₂)
    (c₁ : R₀ + 2 * (β - α) + 3 ≤ R₁) (c₂ : √n * r₂ + (β - α) + 1 ≤ R₁) :
    ∃ L U' : ℝ, 0 ≤ L ∧ 0 ≤ U' ∧ ∀ α' β' : ℝ, α ≤ α' → α' < β' → β' ≤ β → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ (Ψ : (Fin (n + 1) → ℝ) → W) (Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W), Solves univ K (flat n) 0 0 0 0 V E Ψ Ψ₁ Ψ₂ → Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ →
      (β' - α') * ∫ f in disc n R₀, full K⁻¹ Ψ Ψ₁ (join a₀ f) ≤ L * ∫ a in α'..β', ∫ f in disc n (R₀ + (β - α) + 1), ‖Ψ (join a f)‖ ^ 2 ∧
      ∀ a ∈ Icc α β, ∫ f in disc n (√n * r₂), full K⁻¹ Ψ Ψ₁ (join a f) ≤ U' * ∫ f in disc n R₀, full K⁻¹ Ψ Ψ₁ (join a₀ f) := by
  letI := InnerProductSpace.complexToReal (G := W)
  have C0 := T.grow h₀
  have d0 : 0 ≤ β - α := sub_nonneg.mpr (h₀.1.trans h₀.2)
  have R10 : 0 ≤ R₁ := by linarith
  have m0 := half_pos T.low
  obtain ⟨M, b, b0, bd⟩ := T.bounds R10
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp ((2 * C + 1 + 1) * (β - α)) := ⟨_, rfl⟩
  have X0 : 0 < X := hX ▸ Real.exp_pos _
  obtain ⟨G, hG⟩ : ∃ G, G = (1 + b) * Θ := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  obtain ⟨U, hU⟩ : ∃ U, U = X * (R₁ ^ 4 * G) := ⟨_, rfl⟩
  have U0 : 0 ≤ U := by rw [hU]; positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = R₀ + (β - α) + 1 / 2 := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  have e : ρ + 1 / 2 = R₀ + (β - α) + 1 := by rw [hρ]; ring
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 + (v / 2)⁻¹) * (256 * (X * ρ ^ 4)) := ⟨_, rfl⟩
  have Y0 : 0 < Y := by rw [hY]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = X * ((R₁ ^ 4 * (P ^ 2 * (1 + (v / 2)⁻¹) + b) + n * (R₁ ^ 4 * (M ^ 2 * ((v / 2)⁻¹ * (16 * (X * R₁ ^ 4)))))) * G) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨L, L0, main⟩ := closing_thin (n := n) (W := W) (α := α) (β := β) (C := 2 * C + 1) (r := ρ + 1 / 2) (b := b) m0 (by positivity) b0 U0 Y0 A0
  refine ⟨L, (1 + (v / 2)⁻¹) * U, L0, by positivity, fun α' β' hα w hβ => ?_⟩
  obtain ⟨κ₁, κ₁0, main⟩ := main α' β' hα w hβ
  refine ⟨max 1 (max (4 * C) κ₁⁻¹), le_max_left _ _, fun K hK Ψ Ψ₁ Ψ₂ so st => ?_⟩
  have K1 : 1 ≤ K := (le_max_left _ _).trans hK
  have K2 : 4 * C ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have K3 : κ₁⁻¹ ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have g := solution_near T C0 K1 K2 R10 b0 so bd
  obtain ⟨e₀, he⟩ : ∃ e₀, e₀ = ∫ f in disc n R₀, full K⁻¹ Ψ Ψ₁ (join a₀ f) := ⟨_, rfl⟩
  have e0 : 0 ≤ e₀ := by rw [he]; exact integral_nonneg fun f => by unfold full; positivity
  have s1 : ∫ f in disc n R₁, dens K⁻¹ (both K⁻¹ V E) Ψ Ψ₁ (join a₀ f) ≤ G * e₀ := by
    have := (g.start h₀).trans (mul_le_mul_of_nonneg_left (show ∫ f in disc n R₁, full K⁻¹ Ψ Ψ₁ (join a₀ f) ≤ Θ * e₀ by rw [he]; exact st.bulk) (by positivity))
    rwa [← mul_assoc, ← hG] at this
  have up : ∀ s, 0 ≤ s → s + (β - α) + 1 ≤ R₁ → ∀ a ∈ Icc α β, ∫ f in disc n s, dens K⁻¹ (both K⁻¹ V E) Ψ Ψ₁ (join a f) ≤ U * e₀ := fun s s0 le a ha => by
    have := (g.up h₀ ha s0 le).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s1 (by positivity)) (Real.exp_pos _).le)
    rw [← hX] at this
    rw [hU]
    linarith
  have low : ∀ a ∈ Icc α β, e₀ ≤ Y * ∫ f in disc n (ρ + 1 / 2), bump (ρ + 1 / 2) f * dens K⁻¹ (both K⁻¹ V E) Ψ Ψ₁ (join a f) := fun a ha => by
    have := g.keeps h₀ ha R0 hρ.ge
    rwa [← he, ← hX, ← hY] at this
  have mom : ∑ x : Fin n, ∫ f in disc n R₁, K⁻¹ ^ 4 * ∑ i, ‖Ψ₂ i x.succ (join a₀ f)‖ ^ 2 ≤ P ^ 2 * ∫ f in disc n R₁, full K⁻¹ Ψ Ψ₁ (join a₀ f) := by
    refine st.momenta.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg P))
    exact more_fields (disc_compact R₁) (disc_mono R0 (by linarith)) a₀ (full K⁻¹ Ψ Ψ₁) (full_cont g.twice.cont g.twice.cont₁) (full_pos _ _ _)
  have sec : ∀ a ∈ Icc α β, ∑ x : Fin n, ∫ f in disc n (ρ + 1 / 2), second K⁻¹ (both K⁻¹ V E) Ψ₁ Ψ₂ x (join a f) ≤ A * e₀ := fun a ha => by
    have := (g.seconds h₀ ha (r := ρ + 1 / 2) (by positivity) (by rw [e]; linarith) mom).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s1 (by positivity)) (Real.exp_pos _).le)
    rw [← hX] at this
    rw [hA]
    linarith
  have sub : disc n (ρ + 1 / 2) ⊆ disc n R₁ := disc_mono (by positivity) (by rw [e]; linarith)
  have last := main K⁻¹ _ _ Ψ Ψ₁ Ψ₂ g.pos (inv_le_of_inv_le₀ κ₁0 K3) g.firm g.twice g.holds (fun a ha f hf => g.top a ha f (sub hf)) e₀ e0 (up _ (by positivity) (by rw [e]; linarith)) low sec
  rw [e] at last
  rw [he] at last up
  refine ⟨last, fun a ha => ?_⟩
  refine ((full_le (κ := K⁻¹) g.firm g.twice (disc_compact (n := n) (√n * r₂)) ha).trans (mul_le_mul_of_nonneg_left (up _ (by positivity) c₂ a ha) (by positivity))).trans_eq ?_
  ring
end

#print axioms stretch
#print axioms twice_stretch
#print axioms firm_stretch
#print axioms firm_less
#print axioms bump_stretch
#print axioms sum_stretch
#print axioms soon
#print axioms seen_twice
#print axioms seen_holds
#print axioms hardly
#print axioms closing_thin
#print axioms thin
end Soonafter
