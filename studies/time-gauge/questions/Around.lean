import Ripples
import Weights
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/- Space that closes on itself. In a closed space there is no far away, so every moment differs from an even one everywhere. It is shown for any such space that smooth moments come near to all moments if there are smooth functions near the distances from each place that are not steeper than the distances (`closed`). On a circle these are `arccos (r * cos x)` with `r` a little less than one (`cone`). So the smooth functions on the circle have all that `Ripples` asks for (`smooth`, `fine`). -/
namespace Around
open Set Filter Topology Ripples
open scoped ContDiff

section closed
variable {X : Type*} [MetricSpace X] {𝒮 : Set (X → ℝ)} {I : Set ℝ} {o : ℝ}

/-- What is used of the smooth functions on a closed space. `near`: near the distance from any place there is a smooth function that is not steeper. `least`: the smooth replacement for the least of finitely many smooth functions is smooth. `line`: so are multiples and shifts. -/
structure Cones (𝒮 : Set (X → ℝ)) : Prop where
  near : ∀ y, ∀ ε > 0, ∃ c ∈ 𝒮, (∀ x z, c x ≤ c z + dist x z) ∧ ∀ x, dist x y ≤ c x ∧ c x ≤ dist x y + ε
  least : ∀ (t : Finset X) (f : X → X → ℝ) (β : ℝ), t.Nonempty → (∀ y, f y ∈ 𝒮) → (fun x => -(β * Real.log (∑ y ∈ t, Real.exp (-(f y x / β))))) ∈ 𝒮
  line : ∀ f ∈ 𝒮, ∀ a b : ℝ, (fun x => a + b * f x) ∈ 𝒮

variable [CompactSpace X] [Nonempty X]

/-- **A function on a closed space that is less steep than light has a smooth one near it that is not steeper.** -/
theorem smoothen (S : Cones 𝒮) {C : X → ℝ} {k δ : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ 1) (lip : ∀ x y, C x - C y ≤ k * dist x y) (δ0 : 0 < δ) :
    ∃ G ∈ 𝒮, (∀ x y, G x - G y ≤ k * dist x y) ∧ ∀ x, |G x - C x| ≤ δ := by
  classical
  obtain ⟨t, -, ft, ht⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X)) (show 0 < δ / 3 by linarith)
  lift t to Finset X using ft
  have ne : t.Nonempty := by
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.mp (ht (mem_univ (Classical.arbitrary X)))
    exact ⟨y, hy⟩
  have n1 : (1 : ℝ) ≤ t.card := by exact_mod_cast ne.card_pos
  have l0 : 0 ≤ Real.log t.card := Real.log_nonneg n1
  set β := δ / (Real.log t.card + 1) with hβ
  have β0 : 0 < β := by positivity
  have βl : β * Real.log t.card ≤ δ := by
    rw [hβ, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  choose c cS slope near using fun y => S.near y (δ / 3) (by linarith)
  let f : X → X → ℝ := fun y x => C y + k * c y x
  let Z : X → ℝ := fun x => ∑ y ∈ t, Real.exp (-(f y x / β))
  have Z0 : ∀ x, 0 < Z x := fun x => Finset.sum_pos (fun _ _ => Real.exp_pos _) ne
  refine ⟨fun x => -(β * Real.log (Z x)), S.least t f β ne fun y => S.line _ (cS y) _ _, fun x y => ?_, fun x => ?_⟩
  · have h : Real.exp (-(k * dist x y / β)) * Z y ≤ Z x := by
      show _ * ∑ z ∈ t, _ ≤ ∑ z ∈ t, _
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [← neg_add, neg_le_neg_iff, ← add_div]
      refine div_le_div_of_nonneg_right ?_ β0.le
      show C z + k * c z x ≤ k * dist x y + (C z + k * c z y)
      linarith [mul_le_mul_of_nonneg_left (slope z x y) k0]
    have h := Real.log_le_log (mul_pos (Real.exp_pos _) (Z0 y)) h
    rw [Real.log_mul (Real.exp_pos _).ne' (Z0 y).ne', Real.log_exp] at h
    have := mul_le_mul_of_nonneg_left h β0.le
    rw [mul_add, mul_neg, mul_div_cancel₀ _ β0.ne'] at this
    show -(β * Real.log (Z x)) - -(β * Real.log (Z y)) ≤ _
    linarith
  · rw [abs_le]
    constructor
    · have h : Z x ≤ t.card * Real.exp (-(C x / β)) := by
        rw [← nsmul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun z _ => Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right ?_ β0.le))
        show C x ≤ C z + k * c z x
        linarith [lip x z, mul_le_mul_of_nonneg_left (near z x).1 k0]
      have h := Real.log_le_log (Z0 x) h
      rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at h
      have := mul_le_mul_of_nonneg_left h β0.le
      rw [mul_add, mul_neg, mul_div_cancel₀ _ β0.ne'] at this
      show -δ ≤ -(β * Real.log (Z x)) - C x
      linarith
    · obtain ⟨z, hz, close⟩ := mem_iUnion₂.mp (ht (mem_univ x))
      have close : dist x z < δ / 3 := close
      have h : Real.exp (-(f z x / β)) ≤ Z x := Finset.single_le_sum (f := fun y => Real.exp (-(f y x / β))) (fun _ _ => (Real.exp_pos _).le) hz
      have h := Real.log_le_log (Real.exp_pos _) h
      rw [Real.log_exp] at h
      have := mul_le_mul_of_nonneg_left h β0.le
      rw [mul_neg, mul_div_cancel₀ _ β0.ne'] at this
      have h₁ : f z x ≤ C z + k * (dist x z + δ / 3) := add_le_add_left (mul_le_mul_of_nonneg_left (near z x).2 k0) _
      have h₂ := lip z x
      rw [dist_comm] at h₂
      have h₃ : k * dist x z ≤ dist x z := mul_le_of_le_one_left dist_nonneg k1
      have h₄ : k * (δ / 3) ≤ δ / 3 := mul_le_of_le_one_left (by linarith) k1
      show -(β * Real.log (Z x)) - C x ≤ δ
      linarith

/-- Beside every moment there is a smooth one, moved by the amount `e * r` with a small `r`. -/
theorem beside (S : Cones 𝒮) (oI : IsOpen I) (U : Even.Cut I o X) {δ e : ℝ} (δ0 : 0 < δ) (he : |e| ≤ 1) : ∃ T : Moment I o 𝒮, ∃ r, 0 < r ∧ 2 * r ≤ δ ∧ ∀ x, |T.1.1 x - U.1 x - e * r| ≤ r := by
  obtain ⟨inI, ⟨k, k0, k1, sl⟩, -⟩ := U.2
  obtain ⟨ζ, ζ0, h⟩ := (isCompact_range U.cont).exists_cthickening_subset_open oI (range_subset_iff.mpr inI)
  have room : ∀ x t, |t - U.1 x| ≤ ζ → t ∈ I := fun x t ht => h (Metric.mem_cthickening_of_dist_le t (U.1 x) ζ _ ⟨x, rfl⟩ (by rwa [Real.dist_eq]))
  have r0 : 0 < min (δ / 2) (ζ / 2) := lt_min (by linarith) (by linarith)
  set r := min (δ / 2) (ζ / 2)
  obtain ⟨G, GS, stG, near⟩ := smoothen S k0 k1.le sl r0
  have eq : ∀ x, e * r + 1 * G x - U.1 x - e * r = G x - U.1 x := fun x => by ring
  refine ⟨⟨⟨fun x => e * r + 1 * G x, fun x => room x _ ?_, ⟨k, k0, k1, fun x y => ?_⟩, univ, isCompact_univ, fun x hx => absurd (mem_univ x) hx⟩, S.line G GS _ _⟩, r, r0, by linarith [min_le_left (δ / 2) (ζ / 2)], fun x => ?_⟩
  · have h₁ := abs_add_le (G x - U.1 x) (e * r)
    rw [show G x - U.1 x + e * r = e * r + 1 * G x - U.1 x by ring, abs_mul, abs_of_pos r0] at h₁
    linarith [near x, mul_le_of_le_one_left r0.le he, min_le_right (δ / 2) (ζ / 2)]
  · show e * r + 1 * G x - (e * r + 1 * G y) ≤ _
    linarith [stG x y]
  · show |e * r + 1 * G x - U.1 x - e * r| ≤ r
    rw [eq]; exact near x

/-- **In a closed space the smooth moments come near to all moments.** -/
theorem closed (S : Cones 𝒮) (oI : IsOpen I) : Even.Fine fun T : Moment I o 𝒮 => T.1 where
  above := fun U δ δ0 => by
    obtain ⟨T, r, r0, r₁, h⟩ := beside S oI U (e := 1) δ0 (by rw [abs_one])
    refine ⟨T, fun x => ?_⟩
    have := abs_le.mp (h x)
    constructor <;> linarith
  below := fun U δ δ0 => by
    obtain ⟨T, r, r0, r₁, h⟩ := beside S oI U (e := -1) δ0 (by rw [abs_neg, abs_one])
    refine ⟨T, fun x => ?_⟩
    have := abs_le.mp (h x)
    constructor <;> linarith

/-- The moment that shows the time `t` everywhere. In a closed space it is a moment for every `t`. -/
def even (S : Cones 𝒮) {t : ℝ} (ht : t ∈ I) : Moment I o 𝒮 := ⟨⟨fun _ => t, fun _ => ht, ⟨0, le_rfl, zero_lt_one, fun x y => by rw [sub_self, zero_mul]⟩, univ, isCompact_univ, fun x hx => absurd (mem_univ x) hx⟩, by
  obtain ⟨c, hc, -⟩ := S.near (Classical.arbitrary X) 1 one_pos
  simpa using S.line c hc t 0⟩

theorem two (S : Cones 𝒮) (x : X) {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) (l : t ≤ s) : ∃ r u : Moment I o 𝒮, r.1.1 x = t ∧ u.1.1 x = s ∧ ∀ y, r.1.1 y ≤ u.1.1 y :=
  ⟨even S ht, even S hs, rfl, rfl, fun _ => l⟩

end closed

/-- The circle with the circumference `2 π`. -/
abbrev Round := AddCircle (2 * Real.pi)

instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The smooth functions on the circle: those that are smooth functions of the angle. -/
def Smoothly : Set (Round → ℝ) := {f | ContDiff ℝ ∞ fun x : ℝ => f x}

/-- The shortest way around the circle, as an angle with a sign. -/
theorem way (x : ℝ) : ∃ s : ℝ, |s| = ‖(x : Round)‖ ∧ |s| ≤ Real.pi ∧ Real.cos s = Real.cos x ∧ ∃ n : ℤ, x = s + n * (2 * Real.pi) := by
  refine ⟨x - round ((2 * Real.pi)⁻¹ * x) * (2 * Real.pi), (AddCircle.norm_eq _).symm, ?_, Real.cos_sub_int_mul_two_pi _ _, _, by rw [sub_add_cancel]⟩
  rw [← AddCircle.norm_eq]
  refine (AddCircle.norm_le_half_period _ Real.two_pi_pos.ne').trans (le_of_eq ?_)
  rw [abs_of_pos Real.two_pi_pos]; ring

/-- The distance on the circle. -/
theorem norm_eq (x : ℝ) : ‖(x : Round)‖ = Real.arccos (Real.cos x) := by
  obtain ⟨s, h₁, h₂, h₃, -⟩ := way x
  rw [← h₁, ← h₃, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) h₂]

theorem dist_eq (x y : ℝ) : dist (x : Round) (y : Round) = Real.arccos (Real.cos (x - y)) := by
  rw [dist_eq_norm, ← norm_eq]; rfl

/-- The cone `arccos (r * cos θ)` is near the distance `θ`. -/
theorem bend {θ ε : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ Real.pi) (ε0 : 0 ≤ ε) (ε1 : ε ≤ Real.pi) : θ - ε ≤ Real.arccos (Real.cos ε * Real.cos θ) ∧ Real.arccos (Real.cos ε * Real.cos θ) ≤ θ + ε := by
  have p : 0 ≤ Real.sin θ * Real.sin ε := mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi θ0 θ1) (Real.sin_nonneg_of_nonneg_of_le_pi ε0 ε1)
  constructor
  · rcases le_total θ ε with h | h
    · exact (sub_nonpos.mpr h).trans (Real.arccos_nonneg _)
    · rw [← Real.arccos_cos (sub_nonneg.mpr h) (by linarith)]
      refine Real.arccos_le_arccos ?_
      rw [Real.cos_sub]; linarith
  · rcases le_total Real.pi (θ + ε) with h | h
    · exact (Real.arccos_le_pi _).trans h
    · rw [← Real.arccos_cos (by linarith : 0 ≤ θ + ε) h]
      refine Real.arccos_le_arccos ?_
      rw [Real.cos_add]; linarith

/-- The cone is not steeper than the distance. -/
theorem gentle {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (z s : ℝ) (hs : |s| ≤ Real.pi) : Real.arccos (r * Real.cos (z + s)) ≤ Real.arccos (r * Real.cos z) + |s| := by
  have b : |r * Real.cos z| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg r0]
    exact mul_le_one₀ r1 (abs_nonneg _) (Real.abs_cos_le_one z)
  have b := abs_le.mp b
  set α := Real.arccos (r * Real.cos z) with hα
  have cα : Real.cos α = r * Real.cos z := Real.cos_arccos b.1 b.2
  have α0 : 0 ≤ α := Real.arccos_nonneg _
  rcases le_total Real.pi (α + |s|) with h | h
  · exact (Real.arccos_le_pi _).trans h
  rw [← Real.arccos_cos (by positivity : 0 ≤ α + |s|) h]
  refine Real.arccos_le_arccos ?_
  rw [Real.cos_add, Real.cos_add, cα, Real.cos_abs]
  have s0 : 0 ≤ Real.sin |s| := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) hs
  have sα : r * |Real.sin z| ≤ Real.sin α := by
    rw [hα, Real.sin_arccos]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_abs, mul_pow]
    nlinarith [Real.sin_sq_add_cos_sq z, mul_le_mul r1 r1 r0 zero_le_one]
  have ss : |Real.sin s| = Real.sin |s| := by
    rcases abs_choice s with e | e
    · rw [e] at s0 ⊢; exact abs_of_nonneg s0
    · rw [e, Real.sin_neg] at s0 ⊢; exact abs_of_nonpos (by linarith)
  have h₁ : Real.sin z * Real.sin s ≤ |Real.sin z| * Real.sin |s| := by rw [← ss, ← abs_mul]; exact le_abs_self _
  have h₂ := mul_le_mul_of_nonneg_left h₁ r0
  have h₃ := mul_le_mul_of_nonneg_right sα s0
  linarith

theorem in_range {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε < Real.pi) (x : ℝ) : |Real.cos ε * Real.cos x| < 1 := by
  have h₁ : Real.cos ε < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ε1.le ε0
    rwa [Real.cos_zero] at this
  have h₂ : -1 < Real.cos ε := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi ε0.le le_rfl ε1
    rwa [Real.cos_pi] at this
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one x)).trans_lt (abs_lt.mpr ⟨h₂, h₁⟩)

/-- The cosine, as a function on the circle. -/
noncomputable def cosine : Round → ℝ := Real.cos_periodic.lift

theorem cosine_coe (x : ℝ) : cosine (x : Round) = Real.cos x := Real.cos_periodic.lift_coe x

/-- A smooth function near the distance from the place `y`. -/
noncomputable def cone (ε : ℝ) (y x : Round) : ℝ := ε + Real.arccos (Real.cos ε * cosine (x - y))

theorem cone_smooth {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε < Real.pi) (y : Round) : cone ε y ∈ Smoothly := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e : ∀ x : ℝ, cone ε (b : Round) x = ε + (Real.pi / 2 - Real.arctan (Real.cos ε * Real.cos (x - b) / √(1 - (Real.cos ε * Real.cos (x - b)) ^ 2))) := fun x => by
    have small := in_range ε0 ε1 (x - b)
    rw [← Real.arcsin_eq_arctan ⟨by linarith [(abs_lt.mp small).1], (abs_lt.mp small).2⟩, ← Real.arccos_eq_pi_div_two_sub_arcsin, ← cosine_coe]
    rfl
  show ContDiff ℝ ∞ fun x : ℝ => cone ε (b : Round) x
  simp only [e]
  have u : ContDiff ℝ ∞ fun x : ℝ => Real.cos ε * Real.cos (x - b) := contDiff_const.mul (Real.contDiff_cos.comp (contDiff_id.sub contDiff_const))
  have pos : ∀ x : ℝ, 0 < 1 - (Real.cos ε * Real.cos (x - b)) ^ 2 := fun x => by
    have := in_range ε0 ε1 (x - b)
    have := (sq_lt_one_iff_abs_lt_one _).mpr this
    linarith
  exact contDiff_const.add (contDiff_const.sub (ContDiff.arctan (u.div ((contDiff_const.sub (u.pow 2)).sqrt fun x => (pos x).ne') fun x => (Real.sqrt_pos.mpr (pos x)).ne')))

theorem cones : Cones Smoothly where
  near := fun y ε ε0 => by
    have δ0 : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
    have δ1 : min (ε / 2) 1 < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.two_le_pi])
    have δ2 := min_le_left (ε / 2) 1
    have δ3 : min (ε / 2) 1 ≤ 1 := min_le_right _ _
    generalize min (ε / 2) 1 = δ at δ0 δ1 δ2 δ3
    have r0 : 0 ≤ Real.cos δ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨cone δ (b : Round), cone_smooth δ0 δ1 _, fun x z => ?_, fun x => ?_⟩
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective z
      obtain ⟨s, h₁, h₂, -, n, hn⟩ := way (x - z)
      have e : Real.cos (x - b) = Real.cos (z - b + s) := by
        rw [show x - b = z - b + s + n * (2 * Real.pi) by linarith]; exact Real.cos_add_int_mul_two_pi _ _
      have d : dist (x : Round) (z : Round) = |s| := by rw [dist_eq_norm, h₁]; rfl
      show δ + Real.arccos (Real.cos δ * cosine ((x - b : ℝ) : Round)) ≤ δ + Real.arccos (Real.cos δ * cosine ((z - b : ℝ) : Round)) + dist (x : Round) (z : Round)
      rw [cosine_coe, cosine_coe, e, d]
      linarith [gentle r0 (Real.cos_le_one δ) (z - b) s h₂]
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      have d : dist (x : Round) (b : Round) = Real.arccos (Real.cos (x - b)) := dist_eq x b
      have h := bend (Real.arccos_nonneg (Real.cos (x - b))) (Real.arccos_le_pi _) δ0.le δ1.le
      rw [Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _), ← d] at h
      show dist (x : Round) (b : Round) ≤ δ + Real.arccos (Real.cos δ * cosine ((x - b : ℝ) : Round)) ∧ δ + Real.arccos (Real.cos δ * cosine ((x - b : ℝ) : Round)) ≤ dist (x : Round) (b : Round) + ε
      rw [cosine_coe]
      constructor <;> linarith [h.1, h.2]
  least := fun t f β ne hf => by
    have s : ContDiff ℝ ∞ fun x : ℝ => ∑ y ∈ t, Real.exp (-(f y x / β)) := ContDiff.sum fun y _ => ((show ContDiff ℝ ∞ fun x : ℝ => f y x from hf y).div_const β).neg.exp
    exact (contDiff_const.mul (s.log fun x => (Finset.sum_pos (fun _ _ => Real.exp_pos _) ne).ne')).neg
  line := fun f (h : ContDiff ℝ ∞ fun x : ℝ => f x) a b => contDiff_const.add (contDiff_const.mul h)

theorem smooth : Smooth Smoothly where
  cont := fun f (h : ContDiff ℝ ∞ fun x : ℝ => f x) => (QuotientAddGroup.isQuotientMap_mk (N := AddSubgroup.zmultiples (2 * Real.pi))).continuous_iff.mpr h.continuous
  mul := fun f (h : ContDiff ℝ ∞ fun x : ℝ => f x) g (k : ContDiff ℝ ∞ fun x : ℝ => g x) => h.mul k
  root := fun f (h : ContDiff ℝ ∞ fun x : ℝ => f x) pos => (h.inv fun x => (pos x).ne').sqrt fun x => (inv_pos.mpr (pos x)).ne'
  bump := fun p O hO => by
    obtain ⟨ζ, ζ0, hζ⟩ := Metric.mem_nhds_iff.mp hO
    obtain ⟨c, sc, -, near⟩ := cones.near p (ζ / 4) (by linarith)
    have sc : ContDiff ℝ ∞ fun x : ℝ => c x := sc
    have cc : Continuous c := (QuotientAddGroup.isQuotientMap_mk (N := AddSubgroup.zmultiples (2 * Real.pi))).continuous_iff.mpr sc.continuous
    have z4 : 0 < ζ / 4 := by linarith
    refine ⟨fun x => Weights.plat (-1) (ζ / 2) (ζ / 4) (c x), show ContDiff ℝ ∞ (Weights.plat (-1) (ζ / 2) (ζ / 4) ∘ fun x : ℝ => c x) from Weights.plat_smooth.comp sc, c ⁻¹' Iic (3 * ζ / 4), (isClosed_Iic.preimage cc).isCompact, fun x hx => hζ ?_, fun x hx => ?_, ?_⟩
    · have hx : c x ≤ 3 * ζ / 4 := hx
      exact Metric.mem_ball.mpr (by linarith [(near x).1])
    · have hx : ¬c x ≤ 3 * ζ / 4 := hx
      exact Weights.plat_right z4 (by linarith [not_le.mp hx])
    · filter_upwards [Metric.ball_mem_nhds p z4] with x hx
      have hx : dist x p < ζ / 4 := hx
      exact Weights.plat_one z4 (by linarith [(near x).1, dist_nonneg (x := x) (y := p)]) (by linarith [(near x).2])

/-- **Smooth moments on the circle come near to all moments.** -/
theorem fine {I : Set ℝ} {o : ℝ} (oI : IsOpen I) : Even.Fine fun T : Moment I o Smoothly => T.1 := closed cones oI

/-- From every place on the circle, all distances up to half of the way around occur. -/
theorem far : ∃ ρ > 0, ∀ (x : Round) (d : ℝ), 0 < d → d < ρ → ∃ y, dist x y = d := by
  refine ⟨Real.pi, Real.pi_pos, fun x d d0 d1 => ⟨x + (d : Round), ?_⟩⟩
  rw [dist_self_add_right, norm_eq, Real.arccos_cos d0.le d1.le]

/-- No two places on the circle are farther from each other than half of the way around. -/
theorem near (x y : Round) : dist x y ≤ Real.pi := by
  rw [dist_eq_norm]
  refine (AddCircle.norm_le_half_period _ Real.two_pi_pos.ne').trans (le_of_eq ?_)
  rw [abs_of_pos Real.two_pi_pos]; ring

#print axioms smoothen
#print axioms closed
#print axioms cones
#print axioms smooth
#print axioms fine
end Around
