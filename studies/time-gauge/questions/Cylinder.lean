import Ripples
import Soft
import Tally
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/- Time out of empty space. General relativity in four dimensions without any matter has solutions in which gravitational waves run towards an axis and away from it, the same all around the axis and along it. Kuchař found in 1971 that the geometry of such a universe contains its own clocks: at every place there is a distance `R` from the axis and a time `T`, both made of the geometry only. If one asks for the rest of the geometry when these clocks show a given moment, the constraints of general relativity become the law of a free field, the wave `ψ`, and nothing else is left. Here the space is therefore the half line of the distances `R`, and a function on it is smooth if it is smooth as a function around the axis.
  Lean shows the change of the constraints at one place (`constraints`), that these smooth functions and moments have all that `Ripples` asks for (`smooth`, `fine`), and that the bare questions "is the wave so, when the clocks show this moment?" have one account only: the times and distances with their light (`only`). -/
namespace Cylinder
open Set Filter Topology MeasureTheory Layers Drawn Ripples Upward
open scoped ContDiff NNReal InnerProductSpace

/-- **The constraints of general relativity at one place, before and after the change to the clocks.** `R'`, `T'` say how the distance and the time change along the moment, and `R₂`, `T₂` are their second rates. `g` is the rate of the function `γ` of the geometry, `p` the momentum of `R`. The momentum of `γ` is `-T'`. `e` is the energy of the wave at the place and `f` its flow. The first line is the constraint for going on in time, the second one the constraint for renaming the places. With the momenta `A` of the clock `T` and `B` of the distance `R`, both are linear in `A` and `B`. So they hold if and only if `A` and `B` are fixed by the wave. If the wave has the energy of a field, the part that belongs to the clock `T` is not negative. -/
theorem constraints {R' T' R₂ T₂ g p e f A B : ℝ} (sp : |T'| < R') (hA : A = -g + 2 * (R' * R₂ - T' * T₂) / (R' ^ 2 - T' ^ 2)) (hB : B = p + 2 * (R' * T₂ - T' * R₂) / (R' ^ 2 - T' ^ 2)) :
    T' * p - g * R' + 2 * R₂ + e = R' * A + T' * B + e ∧
    -T' * g + 2 * T₂ + R' * p + f = T' * A + R' * B + f ∧
    ((T' * p - g * R' + 2 * R₂ + e = 0 ∧ -T' * g + 2 * T₂ + R' * p + f = 0) ↔ A + (R' * e - T' * f) / (R' ^ 2 - T' ^ 2) = 0 ∧ B + (R' * f - T' * e) / (R' ^ 2 - T' ^ 2) = 0) ∧
    (|f| ≤ e → 0 ≤ (R' * e - T' * f) / (R' ^ 2 - T' ^ 2)) := by
  have D : 0 < R' ^ 2 - T' ^ 2 := by nlinarith [abs_lt.mp sp, abs_nonneg T', sq_abs T']
  have h₁ : T' * p - g * R' + 2 * R₂ + e = R' * A + T' * B + e := by rw [hA, hB]; field_simp; ring
  have h₂ : -T' * g + 2 * T₂ + R' * p + f = T' * A + R' * B + f := by rw [hA, hB]; field_simp; ring
  refine ⟨h₁, h₂, ?_, fun h => div_nonneg ?_ D.le⟩
  · rw [h₁, h₂]
    constructor
    · rintro ⟨a, b⟩
      constructor
      · field_simp; linear_combination R' * a - T' * b
      · field_simp; linear_combination R' * b - T' * a
    · rintro ⟨a, b⟩
      field_simp at a b
      constructor <;> refine mul_left_cancel₀ D.ne' ?_
      · linear_combination R' * a + T' * b
      · linear_combination T' * a + R' * b
  · have h₃ : T' * f ≤ |T'| * |f| := (le_abs_self _).trans (abs_mul _ _).le
    have h₄ : |T'| * |f| ≤ R' * e := mul_le_mul sp.le h (abs_nonneg _) ((abs_nonneg _).trans sp.le)
    linarith

/-- The smooth functions of the distance from the axis: those that are smooth on the whole line if they are continued evenly. -/
def Round : Set (ℝ≥0 → ℝ) := {f | ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ x, F (-x) = F x) ∧ ∀ r : ℝ≥0, f r = F r}

theorem abs_eq {F : ℝ → ℝ} (e : ∀ x, F (-x) = F x) (x : ℝ) : F (Real.nnabs x) = F x := by
  rw [Real.coe_nnabs]
  rcases abs_choice x with h | h <;> rw [h]
  exact e x

theorem back (r : ℝ≥0) : Real.nnabs (r : ℝ) = r := NNReal.eq (by rw [Real.coe_nnabs]; exact abs_of_nonneg r.2)

theorem back' (r : ℝ≥0) : Real.nnabs (-(r : ℝ)) = r := NNReal.eq (by rw [Real.coe_nnabs, abs_neg]; exact abs_of_nonneg r.2)

theorem mirror : Continuous fun x : ℝ => Real.nnabs x := (continuous_abs (G := ℝ)).subtype_mk fun x => abs_nonneg x

/-- A bounded closed part of the line and its mirror image, seen from the axis. -/
theorem half {C : Set ℝ} (hC : IsCompact C) : IsCompact ((fun r : ℝ≥0 => (r : ℝ)) ⁻¹' (C ∪ Neg.neg ⁻¹' C)) :=
  (isClosed_Ici (a := (0 : ℝ))).isClosedEmbedding_subtypeVal.isCompact_preimage (hC.union ((Homeomorph.neg ℝ).isClosedEmbedding.isCompact_preimage hC))

theorem smooth : Smooth Round where
  cont := by
    rintro f ⟨F, sF, -, h⟩
    rw [show f = fun r : ℝ≥0 => F r from funext h]
    exact sF.continuous.comp NNReal.continuous_coe
  mul := by
    rintro f ⟨F, sF, eF, h⟩ g ⟨G, sG, eG, k⟩
    exact ⟨fun x => F x * G x, sF.mul sG, fun x => by beta_reduce; rw [eF, eG], fun r => by beta_reduce; rw [h, k]⟩
  root := by
    rintro f ⟨F, sF, eF, h⟩ pos
    have p : ∀ x, 0 < F x := fun x => by rw [← abs_eq eF, ← h]; exact pos _
    exact ⟨fun x => √((F x)⁻¹), (sF.inv fun x => (p x).ne').sqrt fun x => (inv_pos.mpr (p x)).ne', fun x => by beta_reduce; rw [eF], fun r => by beta_reduce; rw [h]⟩
  bump := fun p O hO => by
    have hG : (fun x : ℝ => Real.nnabs x) ⁻¹' O ∈ 𝓝 (p : ℝ) := mirror.continuousAt.preimage_mem_nhds (by rwa [back])
    obtain ⟨u, C, su, cC, hC, uo, one⟩ := Bump.exists_bump (p : ℝ) hG
    refine ⟨fun r => 1 - (1 - u r) * (1 - u (-r)), ⟨fun x => 1 - (1 - u x) * (1 - u (-x)), ?_, fun x => by beta_reduce; rw [neg_neg]; ring, fun r => rfl⟩, _, half cC, ?_, fun r hr => ?_, ?_⟩
    · have s : ContDiff ℝ ∞ u := su ⊤
      exact contDiff_const.sub ((contDiff_const.sub s).mul (contDiff_const.sub (s.comp contDiff_neg)))
    · rintro r (hr | hr)
      · have := hC hr
        rwa [mem_preimage, back] at this
      · have : Real.nnabs (-(r : ℝ)) ∈ O := hC hr
        rwa [back'] at this
    · have h₁ : (r : ℝ) ∉ C := fun h => hr (Or.inl h)
      have h₂ : -(r : ℝ) ∉ C := fun h => hr (Or.inr h)
      simp only [uo _ h₁, uo _ h₂]; norm_num
    · have := NNReal.continuous_coe.continuousAt.eventually one
      filter_upwards [this] with r hr
      simp only [hr]; ring

variable {I : Set ℝ} {o : ℝ}

/-- A moment around the axis, continued to the other side. -/
def open_up (U : Even.Cut I o ℝ≥0) : Even.Cut I o ℝ := ⟨fun x => U.1 (Real.nnabs x), fun x => U.2.1 _, by
  obtain ⟨-, ⟨k, k0, k1, sl⟩, -⟩ := U.2
  refine ⟨k, k0, k1, fun x y => (sl _ _).trans (mul_le_mul_of_nonneg_left ?_ k0)⟩
  rw [NNReal.dist_eq, Real.coe_nnabs, Real.coe_nnabs, Real.dist_eq]
  exact abs_abs_sub_abs_le _ _, by
  obtain ⟨-, -, C, hC, z⟩ := U.2
  refine ⟨(fun r : ℝ≥0 => (r : ℝ)) '' C ∪ Neg.neg ⁻¹' ((fun r : ℝ≥0 => (r : ℝ)) '' C), (hC.image NNReal.continuous_coe).union ((Homeomorph.neg ℝ).isClosedEmbedding.isCompact_preimage (hC.image NNReal.continuous_coe)), fun x hx => z _ fun h => hx ?_⟩
  rcases abs_choice x with e | e
  · exact Or.inl ⟨_, h, by show ((Real.nnabs x : ℝ≥0) : ℝ) = x; rw [Real.coe_nnabs, e]⟩
  · exact Or.inr ⟨_, h, by show ((Real.nnabs x : ℝ≥0) : ℝ) = -x; rw [Real.coe_nnabs, e]⟩⟩

/-- A smooth moment on the line, made even and seen from the axis. -/
noncomputable def fold (cI : I.OrdConnected) (T : {T : Even.Cut I o ℝ // ContDiff ℝ ∞ T.1}) : Moment I o Round := ⟨⟨fun r => (T.1.1 r + T.1.1 (-r)) / 2, fun r => by
    have h₁ := T.1.2.1 r
    have h₂ := T.1.2.1 (-r)
    rcases le_total (T.1.1 r) (T.1.1 (-r)) with h | h
    · exact cI.out h₁ h₂ ⟨by linarith, by linarith⟩
    · exact cI.out h₂ h₁ ⟨by linarith, by linarith⟩, by
    obtain ⟨-, ⟨k, k0, k1, sl⟩, -⟩ := T.1.2
    refine ⟨k, k0, k1, fun x y => ?_⟩
    have h₁ := sl x y
    have h₂ := sl (-x) (-y)
    rw [dist_neg_neg] at h₂
    rw [NNReal.dist_eq, ← Real.dist_eq]
    show (_ + _) / 2 - (_ + _) / 2 ≤ _
    linarith, by
    obtain ⟨-, -, C, hC, z⟩ := T.1.2
    refine ⟨_, half hC, fun r hr => ?_⟩
    have h₁ := z r fun h => hr (Or.inl h)
    have h₂ := z (-r) fun h => hr (Or.inr h)
    show (_ + _) / 2 = o
    rw [h₁, h₂]; ring⟩,
  fun x => (T.1.1 x + T.1.1 (-x)) / 2, (T.2.add (T.2.comp contDiff_neg)).div_const 2, fun x => by beta_reduce; rw [neg_neg, add_comm], fun _ => rfl⟩

/-- **Smooth moments around the axis come near to all moments.** -/
theorem fine (oI : IsOpen I) (cI : I.OrdConnected) (ho : o ∈ I) : Even.Fine fun T : Moment I o Round => T.1 := by
  have side : ∀ (U : Even.Cut I o ℝ≥0) (r : ℝ≥0), (open_up U).1 r = U.1 r ∧ (open_up U).1 (-r) = U.1 r := fun U r => by
    exact ⟨congrArg U.1 (back r), congrArg U.1 (back' r)⟩
  constructor
  · intro U δ δ0
    obtain ⟨T, h⟩ := (Soft.fine (X := ℝ) oI ho).above (open_up U) δ δ0
    refine ⟨fold cI T, fun r => ?_⟩
    have h₁ := h r
    have h₂ := h (-r)
    rw [(side U r).1] at h₁
    rw [(side U r).2] at h₂
    show _ ≤ (_ + _) / 2 ∧ (_ + _) / 2 ≤ _
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  · intro U δ δ0
    obtain ⟨T, h⟩ := (Soft.fine (X := ℝ) oI ho).below (open_up U) δ δ0
    refine ⟨fold cI T, fun r => ?_⟩
    have h₁ := h r
    have h₂ := h (-r)
    rw [(side U r).1] at h₁
    rw [(side U r).2] at h₂
    show _ ≤ (_ + _) / 2 ∧ (_ + _) / 2 ≤ _
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- At every distance from the axis there are two smooth moments, one after the other, with any two times. -/
theorem two (cI : I.OrdConnected) (ho : o ∈ I) (x : ℝ≥0) {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) (l : t ≤ s) : ∃ r u : Moment I o Round, r.1.1 x = t ∧ u.1.1 x = s ∧ ∀ y, r.1.1 y ≤ u.1.1 y := by
  obtain ⟨D, D0, hD⟩ := Soft.disc_slope (X := ℝ) zero_le_one
  set ρ : ℝ := 2 * (|t - o| + |s - o|) * D + 1 + x with hρ
  have x0 : (0 : ℝ) ≤ x := x.2
  have ρ0 : 0 < ρ := by positivity
  let φ : ℝ → ℝ := fun z => Soft.disc 1 (ρ⁻¹ • z)
  have sφ : ContDiff ℝ ∞ φ := (Soft.disc_smooth 1).comp (contDiff_const.smul contDiff_id)
  have even : ∀ z, φ (-z) = φ z := fun z => by
    show Soft.disc 1 (ρ⁻¹ • -z) = Soft.disc 1 (ρ⁻¹ • z)
    simp only [Soft.disc, smul_neg, norm_neg]
  have lip : ∀ z y, |φ z - φ y| ≤ D * ρ⁻¹ * |z - y| := fun z y => by
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := (Soft.disc 1 : ℝ → ℝ)) (C := D) (x := ρ⁻¹ • y) (y := ρ⁻¹ • z) (fun x _ => (Soft.disc_smooth 1).differentiable (by simp) x) (fun x _ => hD x) trivial trivial
    rw [← smul_sub, norm_smul, Real.norm_eq_abs ρ⁻¹, abs_of_pos (inv_pos.mpr ρ0), ← mul_assoc] at this
    exact this
  have make : ∀ q ∈ I, |q - o| ≤ |t - o| + |s - o| → ∃ r : Moment I o Round, ∀ z, r.1.1 z = o + (q - o) * φ z := fun q hq big => by
    refine ⟨⟨⟨fun z => o + (q - o) * φ z, fun z => ?_, ⟨1 / 2, by norm_num, by norm_num, fun z y => ?_⟩, _, half (isCompact_closedBall (0 : ℝ) (2 * ρ)), fun z hz => ?_⟩, fun z => o + (q - o) * φ z, contDiff_const.add (contDiff_const.mul sφ), fun z => by beta_reduce; rw [even], fun _ => rfl⟩, fun _ => rfl⟩
    · have h₀ : 0 ≤ φ z := Soft.disc_nonneg
      have h₁ : φ z ≤ 1 := Soft.disc_le_one
      refine cI.uIcc_subset ho hq ?_
      rcases le_total o q with h | h
      · rw [uIcc_of_le h]; constructor <;> nlinarith
      · rw [uIcc_of_ge h]; constructor <;> nlinarith
    · show o + (q - o) * φ z - (o + (q - o) * φ y) ≤ 1 / 2 * dist z y
      have e : o + (q - o) * φ z - (o + (q - o) * φ y) = (q - o) * (φ z - φ y) := by ring
      rw [e, NNReal.dist_eq]
      calc _ ≤ |q - o| * |φ z - φ y| := (le_abs_self _).trans (abs_mul _ _).le
        _ ≤ (|t - o| + |s - o|) * (D * ρ⁻¹ * |(z : ℝ) - y|) := mul_le_mul big (lip z y) (abs_nonneg _) (by positivity)
        _ = (|t - o| + |s - o|) * D * ρ⁻¹ * |(z : ℝ) - y| := by ring
        _ ≤ 1 / 2 * |(z : ℝ) - y| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [← div_eq_mul_inv, div_le_iff₀ ρ0]
          linarith
    · have hz : (z : ℝ) ∉ Metric.closedBall (0 : ℝ) (2 * ρ) := fun h => hz (Or.inl h)
      rw [mem_closedBall_zero_iff, not_le] at hz
      show o + (q - o) * Soft.disc 1 (ρ⁻¹ • (z : ℝ)) = o
      rw [Soft.disc_zero zero_le_one, mul_zero, add_zero]
      rw [norm_smul, Real.norm_eq_abs ρ⁻¹, abs_of_pos (inv_pos.mpr ρ0), ← div_eq_inv_mul, le_div_iff₀ ρ0]
      linarith
  obtain ⟨r, hr⟩ := make t ht (by linarith [abs_nonneg (s - o)])
  obtain ⟨u, hu⟩ := make s hs (by linarith [abs_nonneg (t - o)])
  have one : φ x = 1 := by
    refine Soft.disc_one ?_
    rw [norm_smul, Real.norm_eq_abs ρ⁻¹, abs_of_pos (inv_pos.mpr ρ0), ← div_eq_inv_mul, div_le_one ρ0, Real.norm_of_nonneg x0]
    have : 0 ≤ 2 * (|t - o| + |s - o|) * D := by positivity
    linarith
  refine ⟨r, u, by rw [hr, one]; ring, by rw [hu, one]; ring, fun y => ?_⟩
  rw [hr, hu]
  have : 0 ≤ φ y := Soft.disc_nonneg
  nlinarith

section world
variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {R Q : Type*}

/-- **A question about the wave when the clocks show the moment `r`.** A state of the world that obeys the constraints gives a state `L r x` of the wave for every moment `r` of the clocks. It is fixed by the state `x`. The questions `A q` are the same at all moments. -/
def given (L : R → J ≃ₗᵢ[ℂ] J) (A : Q → J →L[ℂ] J) (r : R) (q : Q) : J →L[ℂ] J := (L r).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L A q ∘L (L r).toContinuousLinearEquiv.toContinuousLinearMap

/-- Its answer is the answer to `A q` in the state of the wave at this moment. -/
theorem answer (L : R → J ≃ₗᵢ[ℂ] J) (A : Q → J →L[ℂ] J) (r : R) (q : Q) (x y : J) : ⟪y, given L A r q x⟫_ℂ = ⟪L r y, A q (L r x)⟫_ℂ := by
  rw [← (L r).inner_map_map y]
  show ⟪L r y, L r ((L r).symm (A q (L r x)))⟫_ℂ = _
  rw [(L r).apply_symm_apply]

end world

variable {m : Measure ℝ≥0} [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure] {K Q : Type*} [AddCommGroup K] [Module ℝ K] [AddCommGroup Q] [Module ℝ Q]
  {see see' see'' : K → ℝ × ℝ≥0 → ℝ} {σ μ : K →ₗ[ℝ] K →ₗ[ℝ] ℝ} {ask : Moment I o Round → Q ≃ₗ[ℝ] K} {push : Test Round → Q} {lapse : Moment I o Round → ℝ≥0 → ℝ}
  {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {W : K → J ≃ₗᵢ[ℂ] J} {Ω : J} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- If the constraints lead the state of the wave to the moment `T` (`solve`), then asking for the wave when the clocks show `T` is asking the question `W (ask T q)` about the field. -/
theorem seen {L : Moment I o Round → J ≃ₗᵢ[ℂ] J} {A : Q → J →L[ℂ] J} {T : Moment I o Round} (solve : ∀ q x, L T (W (ask T q) x) = A q (L T x)) : given L A T = field W ask T := funext fun q => ContinuousLinearMap.ext fun x => by
  show (L T).symm (A q (L T x)) = W (ask T q) x
  rw [← solve, (L T).symm_apply_apply]

/-- **Time comes out of empty space.** Take the bare set of questions "is the wave so, when the clocks of the geometry show this moment?", without the times and the distances that the clocks show. Call one of these occasions later than another one if on some way between them no question draws energy without limit. Then only one spacetime explains this: the times `T` and the distances `R` with their light. -/
theorem only [Nontrivial J] (l : Waves I m see see' see'' σ ask push lapse) (oI : IsOpen I) (cI : I.OrdConnected) (ho : o ∈ I) (w : Kicks.Weyl W σ) (e : Vacuum.Rest W μ Ω)
    (way : ∀ T U : Moment I o Round, (∀ x, T.1.1 x ≤ U.1.1 x) → ∃ c : ℝ → Moment I o Round, c 0 = T ∧ c 1 = U ∧ ∀ s, ∃ v v' : K → V, Vacuum.Carries v v' σ μ (fun q t => ask (c t) q) s)
    {M : Type*} [TopologicalSpace M] [PartialOrder M] [T2Space M] {P : Moment I o Round → Set M} (a : Drawn.Account (field W ask) P) (n : Nudges P) :
    ∃ θ : Even.Event I ℝ≥0 ≃ₜ M, (∀ p q, p ≤ q ↔ θ p ≤ θ q) ∧ ∀ T p, p ∈ Even.upto T.1 ↔ θ p ∈ P T :=
  Ripples.only smooth (fine oI cI ho) l oI cI ho w e way a n

/-- **The clocks themselves come out, too.** Take any other account by times and distances with their light. On every occasion it gives every place `r` a time `T' T r`, and the questions `push χ` ask for the value of the wave there, with the same weights `χ` on the places. Then its times are the times that the clocks of the geometry show, up to one common shift. -/
theorem times [Nontrivial J] (l : Waves I m see see' see'' σ ask push lapse) (oI : IsOpen I) (cI : I.OrdConnected) (ho : o ∈ I) (w : Kicks.Weyl W σ) (e : Vacuum.Rest W μ Ω)
    (way : ∀ T U : Moment I o Round, (∀ x, T.1.1 x ≤ U.1.1 x) → ∃ c : ℝ → Moment I o Round, c 0 = T ∧ c 1 = U ∧ ∀ s, ∃ v v' : K → V, Vacuum.Carries v v' σ μ (fun q t => ask (c t) q) s)
    {I' : Set ℝ} {o' : ℝ} (oI' : IsOpen I') (cI' : I'.OrdConnected) (ho' : o' ∈ I') {T' : Moment I o Round → Even.Cut I' o' ℝ≥0} (acc : Drawn.Account (field W ask) fun T => Even.upto (T' T)) (f : Even.Fine T')
    {see₂ : K → ℝ × ℝ≥0 → ℝ} (along : ∀ h T, Continuous fun x => see₂ h ((T' T).1 x, x)) (pair : ∀ T χ h, σ (ask T (push χ)) h = ∫ x, see₂ h ((T' T).1 x, x) * χ.1 x ∂m)
    (tells : ∀ x, ∀ t ∈ I', ∀ s ∈ I', (∀ h, see₂ h (t, x) = see₂ h (s, x)) → t = s) :
    ∃ τ, ∀ T r, (T' T).1 r = T.1.1 r + τ := by
  have first := Ripples.account smooth (fine oI cI ho) l oI cI ho w e way
  have conn : PreconnectedSpace ℝ≥0 := Subtype.preconnectedSpace (convex_Ici (0 : ℝ)).isPreconnected
  have far : ∃ ρ > 0, ∀ (x : ℝ≥0) (d : ℝ), 0 < d → d < ρ → ∃ y, dist x y = d := ⟨1, one_pos, fun x d hd _ => ⟨x + ⟨d, hd.le⟩, by
    rw [NNReal.dist_eq, NNReal.coe_add, NNReal.coe_mk, sub_add_cancel_left, abs_neg, abs_of_pos hd]⟩⟩
  exact Tally.shift far (T := fun T : Moment I o Round => T.1) oI cI ho oI' cI' ho'
    { same := fun h T => alike smooth (l.along h T).1 (along h T) fun χ => (l.pair T χ h).symm.trans (pair T χ h)
      tells := fun x t ht s hs h => apart l x ht hs h
      tells' := tells
      order := fun T U => Even.nowhere.symm.trans (((first.order T U).symm.trans (acc.order T U)).trans Even.nowhere)
      fine := fine oI cI ho
      fine' := f
      two := fun x t ht s hs h => two cI ho x ht hs h }

#print axioms constraints
#print axioms smooth
#print axioms fine
#print axioms answer
#print axioms seen
#print axioms only
#print axioms times
end Cylinder
