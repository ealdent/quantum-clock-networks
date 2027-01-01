import Around
import Cylinder
import Named
import Numbers
import Observers
import Unsharp
import Unmoved
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/- A closed universe that begins with a big bang, made of gravity only. General relativity in four dimensions without any matter has solutions, found by Gowdy, in which space is closed in all three directions, and gravitational waves run around it in one of them. The area of the other two directions grows from zero, and this area is a clock `T` that the geometry itself shows. The place is an angle `X`, which the geometry shows, too, up to the choice of the place zero. There is no outside, so there is no clock outside.
  Lean shows what the constraints of general relativity become if one asks for the rest of the geometry when these clocks show a given moment (`constraints`). They are the law of a wave `ψ`. Since space is closed, one number is left over: the momentum of the wave, summed up over the whole space, has to be zero, and this is all that is left (`total`). It is then shown that the bare questions about the wave, answered in any state that obeys this last constraint as well, have one account only (`only`). In any account by times and places the times are those of the clock, and time has a beginning (`age`). No motion of the states goes with this time (`still`). That time has a beginning can be read from the order of the events alone (`beginning`). Close to it, the size of the universe in the two directions has no sharp value if it has one today (`lost`). -/
namespace Bang
open Set Filter Topology MeasureTheory Layers Drawn Ripples Around
open scoped ContDiff InnerProductSpace

/-- **The constraints of general relativity at one place, before and after the change to the clocks.** `X'`, `T'` say how the angle and the area change along the moment, and `X₂`, `T₂` are their second rates. `g` is the rate of the function `γ` of the geometry, and `p` the momentum of the area. The momentum of `γ` is `-X'`. `e` is the energy of the wave at the place and `f` its flow. The first line is the constraint for going on in time, the second one the constraint for renaming the places. Both are linear in the momenta `A` of the clock `X` and `B` of the clock `T`. So they hold if and only if `A` and `B` are fixed by the wave, and the part that belongs to `T` is not negative. -/
theorem constraints {X' T' X₂ T₂ g p e f A B : ℝ} (sp : |T'| < X') (hA : A = -g + 2 * (X' * X₂ - T' * T₂) / (X' ^ 2 - T' ^ 2)) (hB : B = p + 2 * (X' * T₂ - T' * X₂) / (X' ^ 2 - T' ^ 2)) :
    -T' * g + 2 * T₂ + X' * p + e = T' * A + X' * B + e ∧
    T' * p - g * X' + 2 * X₂ + f = X' * A + T' * B + f ∧
    ((-T' * g + 2 * T₂ + X' * p + e = 0 ∧ T' * p - g * X' + 2 * X₂ + f = 0) ↔ A + (X' * f - T' * e) / (X' ^ 2 - T' ^ 2) = 0 ∧ B + (X' * e - T' * f) / (X' ^ 2 - T' ^ 2) = 0) ∧
    (|f| ≤ e → 0 ≤ (X' * e - T' * f) / (X' ^ 2 - T' ^ 2)) := by
  obtain ⟨h₁, h₂, h₃, -⟩ := Cylinder.constraints (e := f) (f := e) sp hA hB
  exact ⟨h₂, h₁, and_comm.trans h₃, (Cylinder.constraints (e := e) (f := f) sp hA hB).2.2.2⟩

/-- **What is left of the constraints when space is closed.** Go once around the space, from `0` to `2 π`. The clocks `X` and `T` have the rates `a` and `b` along the moment, which come back to their values after one turn. The wave has the energy `e` and the flow `f`. There is a geometry that belongs to them, which closes and obeys the two constraints at every place, if and only if the momentum of the wave is zero in total. -/
theorem total {a b a' b' e f : ℝ → ℝ} (sp : ∀ x, |b x| < a x) (da : ∀ x, HasDerivAt a (a' x) x) (db : ∀ x, HasDerivAt b (b' x) x) (ce : Continuous e) (cf : Continuous f)
    (ha : a (2 * Real.pi) = a 0) (hb : b (2 * Real.pi) = b 0) :
    (∃ γ g p : ℝ → ℝ, γ (2 * Real.pi) = γ 0 ∧ (∀ x, HasDerivAt γ (g x) x) ∧ ∀ x, -b x * g x + 2 * b' x + a x * p x + e x = 0 ∧ b x * p x - g x * a x + 2 * a' x + f x = 0) ↔
      ∫ x in (0 : ℝ)..2 * Real.pi, (a x * f x - b x * e x) / (a x ^ 2 - b x ^ 2) = 0 := by
  have D : ∀ x, 0 < a x ^ 2 - b x ^ 2 := fun x => by nlinarith [abs_lt.mp (sp x), abs_nonneg (b x), sq_abs (b x), sp x]
  have Ca : Continuous a := continuous_iff_continuousAt.mpr fun x => (da x).continuousAt
  have Cb : Continuous b := continuous_iff_continuousAt.mpr fun x => (db x).continuousAt
  have cq : Continuous fun x => (a x * f x - b x * e x) / (a x ^ 2 - b x ^ 2) := ((Ca.mul cf).sub (Cb.mul ce)).div₀ ((Ca.pow 2).sub (Cb.pow 2)) fun x => (D x).ne'
  have dl : ∀ x, HasDerivAt (fun x => Real.log (a x ^ 2 - b x ^ 2)) (2 * (a x * a' x - b x * b' x) / (a x ^ 2 - b x ^ 2)) x := fun x => by
    refine ((((da x).pow 2).sub ((db x).pow 2)).log (D x).ne').congr_deriv ?_
    show _ / (a x ^ 2 - b x ^ 2) = _
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  constructor
  · rintro ⟨γ, g, p, close, dγ, h⟩
    have e₁ : ∀ x, g x - 2 * (a x * a' x - b x * b' x) / (a x ^ 2 - b x ^ 2) = (a x * f x - b x * e x) / (a x ^ 2 - b x ^ 2) := fun x => by
      have := ((constraints (e := e x) (f := f x) (sp x) rfl rfl).2.2.1.mp (h x)).1
      linarith
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi) (fun x _ => ((dγ x).sub (dl x)).congr_deriv (e₁ x)) (cq.intervalIntegrable _ _)
    rw [this]
    simp only [Pi.sub_apply, close, ha, hb, sub_self]
  · intro z
    let q : ℝ → ℝ := fun x => (a x * f x - b x * e x) / (a x ^ 2 - b x ^ 2)
    refine ⟨fun x => (∫ t in (0 : ℝ)..x, q t) + Real.log (a x ^ 2 - b x ^ 2), fun x => q x + 2 * (a x * a' x - b x * b' x) / (a x ^ 2 - b x ^ 2), fun x => -(2 * (a x * b' x - b x * a' x) / (a x ^ 2 - b x ^ 2)) - (a x * e x - b x * f x) / (a x ^ 2 - b x ^ 2), ?_, fun x => ?_, fun x => ?_⟩
    · show (∫ t in (0 : ℝ)..2 * Real.pi, q t) + _ = (∫ t in (0 : ℝ)..0, q t) + _
      rw [z, intervalIntegral.integral_same, ha, hb]
    · exact (intervalIntegral.integral_hasDerivAt_right (cq.intervalIntegrable _ _) (cq.stronglyMeasurableAtFilter _ _) cq.continuousAt).add (dl x)
    · refine (constraints (e := e x) (f := f x) (sp x) rfl rfl).2.2.1.mpr ⟨?_, ?_⟩
      · show -(q x + _) + _ + q x = 0; ring
      · ring

/-- All times after the big bang. -/
abbrev Since : Set ℝ := Ioi 0

theorem since_open : IsOpen Since := isOpen_Ioi
theorem since_line : Since.OrdConnected := ordConnected_Ioi
theorem since_one : (1 : ℝ) ∈ Since := one_pos (α := ℝ)

/-- **One wave tells all times from each other.** The wave `log t` is the same at all places. It is the even swelling of one direction of space while the other one shrinks. -/
theorem tells {K : Type*} {see : K → ℝ × Round → ℝ} {h₀ : K} (swell : ∀ t ∈ Since, ∀ x, see h₀ (t, x) = Real.log t) : ∀ t ∈ Since, ∀ x, ∀ ε > 0, ∃ (F : Finset K) (η r : ℝ), 0 < η ∧ 0 < r ∧ ∀ s ∈ Since, ε < |s - t| → ∃ h ∈ F,
    (∀ u ∈ Since, ∀ y, |u - s| ≤ r → dist y x ≤ r → see h (t, x) + η ≤ see h (u, y)) ∨ ∀ u ∈ Since, ∀ y, |u - s| ≤ r → dist y x ≤ r → see h (u, y) ≤ see h (t, x) - η := by
  intro t (t0 : 0 < t) x ε ε0
  have up : 0 < Real.log ((t + ε / 2) / t) := Real.log_pos (by rw [lt_div_iff₀ t0]; linarith)
  refine ⟨{h₀}, Real.log ((t + ε / 2) / t), ε / 2, up, by linarith, fun s (s0 : 0 < s) far => ⟨h₀, Finset.mem_singleton_self _, ?_⟩⟩
  rw [Real.log_div (by linarith) t0.ne']
  rcases le_total t s with l | l
  · rw [abs_of_nonneg (sub_nonneg.mpr l)] at far
    refine Or.inl fun u hu y hy _ => ?_
    rw [swell t t0, swell u hu, add_sub_cancel]
    exact Real.log_le_log (by linarith) (by linarith [(abs_le.mp hy).1])
  · rw [abs_of_nonpos (sub_nonpos.mpr l)] at far
    refine Or.inr fun u hu y hy _ => ?_
    have u0 : 0 < u := hu
    rw [swell t t0, swell u hu]
    have h₁ : u ≤ t - ε / 2 := by linarith [(abs_le.mp hy).2]
    have h₂ := Real.log_le_log (mul_pos u0 (by linarith : 0 < t + ε / 2)) (show u * (t + ε / 2) ≤ t * t by nlinarith)
    rw [Real.log_mul u0.ne' (by linarith), Real.log_mul t0.ne' t0.ne'] at h₂
    linarith

variable [MeasurableSpace Round] [BorelSpace Round] {m : Measure Round} [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure] {K Q : Type*} [AddCommGroup K] [Module ℝ K] [AddCommGroup Q] [Module ℝ Q]
  {see see' see'' : K → ℝ × Round → ℝ} {σ μ : K →ₗ[ℝ] K →ₗ[ℝ] ℝ} {ask : Moment Since 1 Smoothly → Q ≃ₗ[ℝ] K} {push : Test Smoothly → Q} {lapse : Moment Since 1 Smoothly → Round → ℝ}
  {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {W : K → J ≃ₗᵢ[ℂ] J} {Ω : J} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section world
variable {G : Type*} {turn : G → J ≃ₗᵢ[ℂ] J} {ψ : {x : J // ∀ g, turn g x = x}} {J' : Type*} [NormedAddCommGroup J'] [InnerProductSpace ℂ J'] {E' : Moment Since 1 Smoothly → Q → J' →L[ℂ] J'} {ψ' : J'}

instance : Nonempty (Moment Since 1 Smoothly) := ⟨even cones since_one⟩

/-- **Time and light come out of a closed universe without anything outside of it.** The universe is in one state `ψ`. It may be any state that obeys all constraints: `turn` moves the wave around the space, and the total momentum of the wave is zero in the states that this leaves as they are. Take only the numbers that the questions have in this state, without the times and places that the clocks show. So `E'` is any system of questions with a state `ψ'` that has the same numbers. Call one occasion later than another one if on some way between them no question draws energy without limit. Then only one spacetime explains the numbers: the times `T` since the big bang, the circle of the angles `X`, and light. -/
theorem only [CompleteSpace J] [CompleteSpace J'] [Nontrivial J] (l : Waves Since m see see' see'' σ ask push lapse) (w : Kicks.Weyl W σ) (e : Vacuum.Rest W μ Ω)
    (way : ∀ T U : Moment Since 1 Smoothly, (∀ x, T.1.1 x ≤ U.1.1 x) → ∃ c : ℝ → Moment Since 1 Smoothly, c 0 = T ∧ c 1 = U ∧ ∀ s, ∃ v v' : K → V, Vacuum.Carries v v' σ μ (fun q t => ask (c t) q) s)
    (mix : Numbers.Mixing W) (ψ0 : ψ.1 ≠ 0) (same : Numbers.Same (field W ask) (fun _ : Unit => ψ.1) E' fun _ => ψ') (full : Numbers.Reach E' fun _ : Unit => ψ')
    {M : Type*} [TopologicalSpace M] [PartialOrder M] [T2Space M] {P : Moment Since 1 Smoothly → Set M} (a : Drawn.Account E' P) (n : Nudges P) :
    ∃ θ : Even.Event Since Round ≃ₜ M, (∀ p q, p ≤ q ↔ θ p ≤ θ q) ∧ ∀ T p, p ∈ Even.upto T.1 ↔ θ p ∈ P T :=
  Ripples.only smooth (fine since_open) l since_open since_line since_one w e way (Numbers.enough mix ψ0 same full a) n

/-- **How long it is since the big bang comes out, too.** Take any other account of the same numbers by times and places on the circle with their light. On every occasion it gives every place `r` a time `T' T r`, and the questions `push χ` ask for the value of the wave there, with the same weights `χ` on the places. Nothing is asked of its stretch `I'` of times. Then this stretch has a beginning `τ` and no end, and the time since then is the time that the clock `T` shows. Its unit is the size of the circle. -/
theorem age [CompleteSpace J] [CompleteSpace J'] [Nontrivial J] (l : Waves Since m see see' see'' σ ask push lapse) (w : Kicks.Weyl W σ) (e : Vacuum.Rest W μ Ω)
    (way : ∀ T U : Moment Since 1 Smoothly, (∀ x, T.1.1 x ≤ U.1.1 x) → ∃ c : ℝ → Moment Since 1 Smoothly, c 0 = T ∧ c 1 = U ∧ ∀ s, ∃ v v' : K → V, Vacuum.Carries v v' σ μ (fun q t => ask (c t) q) s)
    (mix : Numbers.Mixing W) (ψ0 : ψ.1 ≠ 0) (same : Numbers.Same (field W ask) (fun _ : Unit => ψ.1) E' fun _ => ψ') (full : Numbers.Reach E' fun _ : Unit => ψ')
    {I' : Set ℝ} {o' : ℝ} (oI' : IsOpen I') (cI' : I'.OrdConnected) (ho' : o' ∈ I') {T' : Moment Since 1 Smoothly → Even.Cut I' o' Round} (acc : Drawn.Account E' fun T => Even.upto (T' T)) (f : Even.Fine T')
    {see₂ : K → ℝ × Round → ℝ} (along : ∀ h T, Continuous fun x => see₂ h ((T' T).1 x, x)) (pair : ∀ T χ h, σ (ask T (push χ)) h = ∫ x, see₂ h ((T' T).1 x, x) * χ.1 x ∂m)
    (tells' : ∀ x, ∀ t ∈ I', ∀ s ∈ I', (∀ h, see₂ h (t, x) = see₂ h (s, x)) → t = s) :
    ∃ τ, I' = Ioi τ ∧ ∀ T r, (T' T).1 r = τ + T.1.1 r := by
  have first := Ripples.account smooth (fine since_open) l since_open since_line since_one w e way
  have acc := Numbers.enough mix ψ0 same full acc
  obtain ⟨τ, hτ⟩ := Tally.shift far (T := fun T : Moment Since 1 Smoothly => T.1) since_open since_line since_one oI' cI' ho'
    { same := fun h T => alike smooth (l.along h T).1 (along h T) fun χ => (l.pair T χ h).symm.trans (pair T χ h)
      tells := fun x t ht s hs h => apart l x ht hs h
      tells' := tells'
      order := fun T U => Even.nowhere.symm.trans (((first.order T U).symm.trans (acc.order T U)).trans Even.nowhere)
      fine := fine since_open
      fine' := f
      two := fun x t ht s hs h => two cones x ht hs h }
  refine ⟨τ, Subset.antisymm (fun t ht => ?_) (fun t ht => ?_), fun T r => by rw [hτ, add_comm]⟩
  · obtain ⟨T, hT⟩ := f.below ⟨fun _ => t, fun _ => ht, ⟨0, le_rfl, zero_lt_one, fun x y => by rw [sub_self, zero_mul]⟩, univ, isCompact_univ, fun x hx => absurd (mem_univ x) hx⟩ 1 one_pos
    have h₁ : (T' T).1 0 ≤ t := (hT 0).2
    have h₂ : 0 < T.1.1 0 := T.1.2.1 0
    rw [hτ] at h₁
    show τ < t
    linarith
  · have ht : τ < t := ht
    have := (T' (even cones (show t - τ ∈ Since from sub_pos.mpr ht))).2.1 0
    rw [hτ] at this
    have e : t - τ + τ ∈ I' := this
    rwa [sub_add_cancel] at e

end world

/-- **There is time, but no motion.** Let `t` be earlier than `u`. By the energies that the questions add, the occasion at the time `u` is later than the one at the time `t`. But no motion of the states takes the questions at the time `t` to the same questions at the time `u`. The `χ n` ask for the values of shorter and shorter waves around the space, the `n`-th one with the weight `√n * cos (n X)`. In the vacuum the spread of the answers comes near to `c / t` (`fade`), by the known form of the waves far from the big bang. So it is less at later times, and a motion could not change it. -/
theorem still [Nontrivial J] (l : Waves Since m see see' see'' σ ask push lapse) (w : Kicks.Weyl W σ) (e : Vacuum.Rest W μ Ω)
    (way : ∀ T U : Moment Since 1 Smoothly, (∀ x, T.1.1 x ≤ U.1.1 x) → ∃ c : ℝ → Moment Since 1 Smoothly, c 0 = T ∧ c 1 = U ∧ ∀ s, ∃ v v' : K → V, Vacuum.Carries v v' σ μ (fun q t => ask (c t) q) s)
    {χ : ℕ → Q} {c : ℝ} (c0 : 0 < c) (fade : ∀ t (ht : t ∈ Since), Unmoved.Fades σ μ (fun n => ask (even cones ht) (χ n)) (c / t)) {t u : ℝ} (ht : t ∈ Since) (hu : u ∈ Since) (lt : t < u) :
    After (field W ask) (even cones ht) (even cones hu) ∧ ¬Upward.Later (field W ask) (even cones ht) (even cones hu) := by
  refine ⟨((Ripples.account smooth (fine since_open) l since_open since_line since_one w e way).order _ _).mpr (Even.nowhere.mpr fun _ => lt.le), Unmoved.not_later (ι := ask) w e (fade t ht) (fade u hu) ?_⟩
  exact (div_lt_div_of_pos_left c0 ht lt).ne'

section names
variable {F : ℝ → ℝ} {Q₂ : Type*} [AddCommGroup Q₂] [Module ℝ Q₂] {ask₂ : Moment Since 1 Smoothly → Q₂ ≃ₗ[ℝ] K} {push₂ : Test Smoothly → Q₂}

omit [MeasurableSpace Round] [BorelSpace Round] in
/-- A positive smooth function of the time is a factor. -/
theorem factor (sF : ContDiffOn ℝ ∞ F Since) (pos : ∀ t ∈ Since, 0 < F t) : Named.Factor Since 1 Smoothly (fun p => F p.1) (fun p => deriv F p.1) fun p => deriv (deriv F) p.1 := by
  obtain ⟨d₀, s₁⟩ := (contDiffOn_infty_iff_deriv_of_isOpen since_open).mp sF
  obtain ⟨d₁, s₂⟩ := (contDiffOn_infty_iff_deriv_of_isOpen since_open).mp s₁
  have rate : ∀ {G : ℝ → ℝ}, DifferentiableOn ℝ G Since → ∀ t ∈ Since, HasDerivAt G (deriv G t) t := fun d t ht => ((d t ht).differentiableAt (since_open.mem_nhds ht)).hasDerivAt
  have cont : ∀ {G : ℝ → ℝ}, ContDiffOn ℝ ∞ G Since → ContinuousOn (fun p : ℝ × Round => G p.1) (Since ×ˢ univ) := fun s => s.continuousOn.comp continuous_fst.continuousOn fun p hp => hp.1
  have along : ∀ {G : ℝ → ℝ}, ContDiffOn ℝ ∞ G Since → ∀ T : Moment Since 1 Smoothly, (fun x => G (T.1.1 x)) ∈ Smoothly := fun s T => s.comp_contDiff (show ContDiff ℝ ∞ fun x : ℝ => T.1.1 x from T.2) fun x => T.1.2.1 _
  exact ⟨fun t ht _ => pos t ht, fun _ => rate d₀, fun _ => rate d₁, ⟨cont sF, cont s₁, cont s₂⟩, fun T => ⟨along sF T, along s₁ T⟩⟩

omit [MeasurableSpace Round] [BorelSpace Round] [AddCommGroup K] [Module ℝ K] in
/-- **Two waves tell a time from all others, whatever the factor is.** The waves `a + b * log t` are the same at all places. One of them is one at the time `t` and not positive at all later times that are not close to it, another one at all earlier ones. -/
theorem early (swells : ∀ a b : ℝ, ∃ h, ∀ t ∈ Since, ∀ x, see h (t, x) = a + b * Real.log t) : ∀ t ∈ Since, ∀ x, ∀ ε > 0, ∃ (F : Finset K) (r : ℝ), 0 < r ∧ ∀ s ∈ Since, ε < |s - t| → ∃ h ∈ F, see h (t, x) = 1 ∧ ∀ u ∈ Since, ∀ y, |u - s| ≤ r → dist y x ≤ r → see h (u, y) ≤ 0 := by
  classical
  intro t (t0 : 0 < t) x ε ε0
  have up : 0 < Real.log ((t + ε / 2) / t) := Real.log_pos (by rw [lt_div_iff₀ t0]; linarith)
  have eL : Real.log ((t + ε / 2) / t) = Real.log (t + ε / 2) - Real.log t := Real.log_div (by linarith) t0.ne'
  set L := Real.log ((t + ε / 2) / t)
  obtain ⟨h₁, H₁⟩ := swells (1 + Real.log t / L) (-(1 / L))
  obtain ⟨h₂, H₂⟩ := swells (1 - Real.log t / L) (1 / L)
  refine ⟨{h₁, h₂}, ε / 2, by linarith, fun s (s0 : 0 < s) far => ?_⟩
  rcases le_total t s with l | l
  · rw [abs_of_nonneg (sub_nonneg.mpr l)] at far
    refine ⟨h₁, by simp, by rw [H₁ t t0]; ring, fun u hu y hy _ => ?_⟩
    have := Real.log_le_log (by linarith) (show t + ε / 2 ≤ u by linarith [(abs_le.mp hy).1])
    rw [H₁ u hu, show 1 + Real.log t / L + -(1 / L) * Real.log u = (L - (Real.log u - Real.log t)) / L by field_simp; ring]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) up.le
  · rw [abs_of_nonpos (sub_nonpos.mpr l)] at far
    refine ⟨h₂, by simp, by rw [H₂ t t0]; ring, fun u hu y hy _ => ?_⟩
    have u0 : 0 < u := hu
    have h₃ : u ≤ t - ε / 2 := by linarith [(abs_le.mp hy).2]
    have h₄ := Real.log_le_log (mul_pos u0 (by linarith : 0 < t + ε / 2)) (show u * (t + ε / 2) ≤ t * t by nlinarith)
    rw [Real.log_mul u0.ne' (by linarith), Real.log_mul t0.ne' t0.ne'] at h₄
    rw [H₂ u hu, show 1 - Real.log t / L + 1 / L * Real.log u = (L + (Real.log u - Real.log t)) / L by field_simp; ring]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) up.le

omit [BorelSpace Round] [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure] in
/-- **The time does not depend on the unit in which the wave is counted at each time.** Which question at one time is the same question as which one at another time? One may multiply the wave by any positive smooth function `F` of the time and ask for the value of `F ψ`. The questions about `F ψ` have all that is used about the questions about `ψ`. So `only`, `age` and all other theorems here hold for them as well, with the same spacetime, the same beginning and the same time since then. -/
theorem rescaled (l : Waves Since m see see' see'' σ ask push lapse) (sF : ContDiffOn ℝ ∞ F Since) (pos : ∀ t ∈ Since, 0 < F t) (swells : ∀ a b : ℝ, ∃ h, ∀ t ∈ Since, ∀ x, see h (t, x) = a + b * Real.log t)
    (joint : ∀ h, ContinuousOn (see h) (Since ×ˢ univ) ∧ ContinuousOn (see' h) (Since ×ˢ univ)) (along : ∀ h (T : Moment Since 1 Smoothly), (fun x => see h (T.1.1 x, x)) ∈ Smoothly)
    (free : ∀ t ∈ Since, ∀ x, ∃ h k, see h (t, x) = 0 ∧ see k (t, x) = 0 ∧ 0 < see' h (t, x) * see'' k (t, x) - see' k (t, x) * see'' h (t, x))
    (name : ∀ T χ, ask₂ T (push₂ χ) = ask T (push (Named.times smooth (factor sF pos) T χ))) :
    Waves Since m (fun h p => F p.1 * see h p) (fun h p => deriv F p.1 * see h p + F p.1 * see' h p) (fun h p => deriv (deriv F) p.1 * see h p + 2 * (deriv F p.1 * see' h p) + F p.1 * see'' h p) σ ask₂ push₂ fun T x => F (T.1.1 x) * F (T.1.1 x) * lapse T x :=
  Named.scaled smooth (fun g (hg : ContDiff ℝ ∞ fun x : ℝ => g x) h (hh : ContDiff ℝ ∞ fun x : ℝ => h x) => hg.add hh) l ⟨joint, along, free, early swells⟩ (factor sF pos) name

omit [MeasurableSpace Round] [BorelSpace Round] in
/-- **The states can move for one choice at most.** For the questions about `F ψ` the states may have a motion that goes with the time. If they have one from every time to every later time, `F` is the root of the time, times a constant. That there is a motion for this `F` is a result of Corichi, Cortez and Mena Marugán. So whether the states move depends on what one calls the same question. The time does not depend on it. -/
theorem root [Nontrivial J] (w : Kicks.Weyl W σ) (e : Vacuum.Rest W μ Ω) (pos : ∀ t ∈ Since, 0 < F t) {χ : ℕ → Q} {χ₂ : ℕ → Q₂} {c : ℝ} (c0 : 0 < c) (fade : ∀ t (ht : t ∈ Since), Unmoved.Fades σ μ (fun n => ask (even cones ht) (χ n)) (c / t))
    (name : ∀ t (ht : t ∈ Since) n, ask₂ (even cones ht) (χ₂ n) = F t • ask (even cones ht) (χ n)) (motion : ∀ t (ht : t ∈ Since) u (hu : u ∈ Since), t < u → Upward.Later (field W ask₂) (even cones ht) (even cones hu)) : ∀ t ∈ Since, F t = F 1 * √t := by
  intro t (t0 : 0 < t)
  have key : F t ^ 2 = F 1 ^ 2 * t := by
    have go : ∀ u (hu : u ∈ Since) v (hv : v ∈ Since), u < v → F u ^ 2 * (c / u) = F v ^ 2 * (c / v) := fun u hu v hv l => Named.moves w e (name u hu) (name v hv) (fade u hu) (fade v hv) (motion u hu v hv l)
    have : F t ^ 2 * (c / t) = F 1 ^ 2 * (c / 1) := by
      rcases lt_trichotomy t 1 with h | h | h
      · exact go t t0 1 since_one h
      · rw [h]
      · exact (go 1 since_one t t0 h).symm
    field_simp at this
    linarith
  rw [← Real.sqrt_sq (pos t t0).le, key, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pos 1 since_one).le]

omit [MeasurableSpace Round] [BorelSpace Round] in
/-- **Which angle at one time is the same angle at another time does not matter either.** The geometry shows the angle only up to the place zero, and one may choose this place anew at each time, as `s t`. If it does not move faster than light, the names of the places are those of observers who meet all moments. So `Observers.order` holds for them. -/
theorem turning {s : ℝ → ℝ} (slow : ∀ t ∈ Since, ∀ u ∈ Since, |s t - s u| ≤ |t - u|) : ∃ mo : Moment Since 1 Smoothly → Round → ℝ, Observers.Moves Since 1 Smoothly (fun t y => y + (s t : Round)) mo := by
  refine Observers.clocks since_line (fun y t ht u hu => ?_) (fun t _ x => ⟨x - (s t : Round), sub_add_cancel _ _⟩) since_one
  rw [dist_add_left, dist_eq_norm]
  exact (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (2 * Real.pi)) (m := s t - s u)).trans (slow t ht u hu)

end names

/-- A moment that is moved around the space by the angle `g`. -/
noncomputable def spin (g : Round) (T : Moment Since 1 Smoothly) : Moment Since 1 Smoothly := ⟨⟨fun x => T.1.1 (x + g), fun x => T.1.2.1 _, by
  obtain ⟨-, ⟨k, k0, k1, sl⟩, -⟩ := T.1.2
  exact ⟨k, k0, k1, fun x y => (sl _ _).trans_eq (by rw [dist_add_right])⟩, univ, isCompact_univ, fun x hx => absurd (mem_univ x) hx⟩, by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective g
  have h : ContDiff ℝ ∞ fun x : ℝ => T.1.1 x := T.2
  exact h.comp (contDiff_id.add contDiff_const)⟩

omit [MeasurableSpace Round] [BorelSpace Round] in
/-- **Nobody can tell where the place zero is.** The clocks show the angle `X` only up to the choice of the place zero. In a state that obeys the last constraint this choice does not matter: the numbers do not change if all moments and all weights are moved around the space together. `κ g` moves the weights. -/
theorem origin {turn : Round → J ≃ₗᵢ[ℂ] J} {κ : Round → Q → Q} (move : ∀ g T q x, turn g (W (ask T q) x) = W (ask (spin g T) (κ g q)) (turn g x)) (ψ : {x : J // ∀ g, turn g x = x}) (g : Round) (v w : List (Moment Since 1 Smoothly × Q)) :
    ⟪Numbers.ask (field W ask) (v.map (Prod.map (spin g) (κ g))) ψ.1, Numbers.ask (field W ask) (w.map (Prod.map (spin g) (κ g))) ψ.1⟫_ℂ = ⟪Numbers.ask (field W ask) v ψ.1, Numbers.ask (field W ask) w ψ.1⟫_ℂ :=
  Numbers.turned (s := fun _ : Unit => ψ.1) (turn g) (spin g) (κ g) (move g) (fun _ => ψ.2 g) v w () ()

omit [MeasurableSpace Round] [BorelSpace Round] in
/-- **That time has a beginning can be read from the order of the events alone.** In a universe with the space of a circle, time has a beginning if and only if there are two events that have no common past: nothing that happened before the one also happened before the other one. -/
theorem beginning {I : Set ℝ} (oI : IsOpen I) (ne : I.Nonempty) : (∃ p q : Even.Event I Round, ∀ z, z ≤ p → ¬z ≤ q) ↔ BddBelow I := by
  constructor
  · rintro ⟨p, q, h⟩
    by_contra no
    rw [not_bddBelow_iff] at no
    obtain ⟨t, ht, lt⟩ := no (min p.1.1 q.1.1 - Real.pi)
    have h₁ := min_le_left p.1.1 q.1.1
    have h₂ := min_le_right p.1.1 q.1.1
    refine h ⟨(t, 0), ht⟩ (Even.le_iff.mpr ((near _ _).trans ?_)) (Even.le_iff.mpr ((near _ _).trans ?_))
    · show Real.pi ≤ p.1.1 - t; linarith
    · show Real.pi ≤ q.1.1 - t; linarith
  · intro b
    have g := isGLB_csInf ne b
    obtain ⟨t, ht, lt⟩ := (isGLB_lt_iff g).mp (show sInf I < sInf I + 1 by linarith)
    have low : ∀ s ∈ I, sInf I < s := fun s hs => by
      obtain ⟨ζ, ζ0, hζ⟩ := Metric.isOpen_iff.mp oI s hs
      have := g.1 (hζ (show s - ζ / 2 ∈ Metric.ball s ζ by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
      linarith
    refine ⟨⟨(t, 0), ht⟩, ⟨(t, ((Real.pi : ℝ) : Round)), ht⟩, fun z h₁ h₂ => ?_⟩
    have h₁ := Even.le_iff.mp h₁
    have h₂ := Even.le_iff.mp h₂
    have h₃ := low _ z.2
    have d : dist (0 : Round) ((Real.pi : ℝ) : Round) = Real.pi := by
      rw [dist_zero_left, norm_eq, Real.arccos_cos Real.pi_pos.le le_rfl]
    have h₄ := dist_triangle_left (0 : Round) ((Real.pi : ℝ) : Round) z.1.2
    have h₁ : dist z.1.2 (0 : Round) ≤ t - z.1.1 := h₁
    have h₂ : dist z.1.2 ((Real.pi : ℝ) : Round) ≤ t - z.1.1 := h₂
    rw [d] at h₄
    linarith [Real.two_le_pi]

omit [MeasurableSpace Round] [BorelSpace Round] in
/-- **The big bang is part of every account.** Let `θ` take the events of this universe to those of another account, such that the order stays. Then there are two events in this account that have no common past, too, and any two events have a common future. So the beginning cannot be explained away, and it is not at the other end. -/
theorem begins {M : Type*} [TopologicalSpace M] [PartialOrder M] (θ : Even.Event Since Round ≃ₜ M) (ord : ∀ p q, p ≤ q ↔ θ p ≤ θ q) : (∃ p q : M, ∀ z, z ≤ p → ¬z ≤ q) ∧ ∀ p q : M, ∃ z, p ≤ z ∧ q ≤ z := by
  constructor
  · obtain ⟨p, q, h⟩ := (beginning since_open ⟨1, since_one⟩).mpr ⟨0, fun t (ht : 0 < t) => ht.le⟩
    refine ⟨θ p, θ q, fun z h₁ h₂ => h (θ.symm z) ?_ ?_⟩
    · rwa [ord, θ.apply_symm_apply]
    · rwa [ord, θ.apply_symm_apply]
  · intro p q
    have late : 0 < max (θ.symm p).1.1 (θ.symm q).1.1 + Real.pi := by
      have h₁ : 0 < (θ.symm p).1.1 := (θ.symm p).2
      linarith [le_max_left (θ.symm p).1.1 (θ.symm q).1.1, Real.pi_pos]
    let z : Even.Event Since Round := ⟨(_, 0), late⟩
    have go : ∀ p, (θ.symm p).1.1 + Real.pi ≤ z.1.1 → p ≤ θ z := fun p h => by
      have := (ord (θ.symm p) z).mp (Even.le_iff.mpr ((near _ _).trans (by linarith)))
      rwa [θ.apply_symm_apply] at this
    refine ⟨θ z, go p ?_, go q ?_⟩
    · show _ ≤ max _ _ + Real.pi; linarith [le_max_left (θ.symm p).1.1 (θ.symm q).1.1]
    · show _ ≤ max _ _ + Real.pi; linarith [le_max_right (θ.symm p).1.1 (θ.symm q).1.1]

/-- The question for the size of the universe at the time `t` in one of its two even directions. More precisely, it asks for the logarithm of this size, averaged over the space. `one` is the weight that is one at all places. -/
noncomputable def size (ask : Moment Since 1 Smoothly → Q ≃ₗ[ℝ] K) (push : Test Smoothly → Q) (one : Test Smoothly) {t : ℝ} (ht : t ∈ Since) : K := ask (even cones ht) (push one)

omit [BorelSpace Round] [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure] in
/-- **The size at one time and the size at another time disturb each other.** The question for the size at the time `u` adds a wave that is the same at all places, is zero at the time `u`, and obeys the law of the waves. So it is a multiple of `log (t / u)` (`grow`). -/
theorem sizes (l : Waves Since m see see' see'' σ ask push lapse) {one : Test Smoothly} (o1 : ∀ x, one.1 x = 1) {c : ℝ} (grow : ∀ u (hu : u ∈ Since), ∀ t ∈ Since, ∀ x, see (size ask push one hu) (t, x) = c * Real.log (t / u))
    {t u : ℝ} (ht : t ∈ Since) (hu : u ∈ Since) : σ (size ask push one ht) (size ask push one hu) = c * Real.log (t / u) * m.real univ := by
  have := l.pair (even cones ht) one (size ask push one hu)
  refine this.trans ?_
  have e : ∀ x, see (size ask push one hu) ((even (o := 1) cones ht).1.1 x, x) * one.1 x = c * Real.log (t / u) := fun x => by rw [o1, mul_one]; exact grow u hu t ht x
  simp only [e]
  rw [integral_const, smul_eq_mul, mul_comm]

omit [BorelSpace Round] in
/-- **Close to the big bang the size of the universe has no nearly sharp value.** Take any state in which the question for the size has a mean and a spread at all times. Then the spread at the time `t` is above any limit `C` if `t` is close enough to the big bang. `v t` is the rate at which the question for the size at the time `t` changes the state, and `β t` is the mean of the answers. Their spread is the length of `v t - i β t x`. -/
theorem lost [Nontrivial J] (l : Waves Since m see see' see'' σ ask push lapse) (w : Kicks.Weyl W σ) {one : Test Smoothly} (o1 : ∀ x, one.1 x = 1) {c : ℝ} (c0 : 0 < c) (grow : ∀ u (hu : u ∈ Since), ∀ t ∈ Since, ∀ x, see (size ask push one hu) (t, x) = c * Real.log (t / u))
    {x : J} (x0 : x ≠ 0) {v : ℝ → J} (rate : ∀ t (ht : t ∈ Since), HasDerivAt (fun r : ℝ => W (r • size ask push one ht) x) (v t) 0) (β : ℝ → ℝ) (C : ℝ) :
    ∃ δ > 0, ∀ t ∈ Since, t < δ → C < ‖v t - (Complex.I * β t) • x‖ := by
  have M0 : 0 < m.real univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (isOpen_univ.measure_pos m univ_nonempty).ne' (isCompact_univ.measure_lt_top).ne
  have κ0 : 0 < c * m.real univ * ‖x‖ ^ 2 := by have := norm_pos_iff.mpr x0; positivity
  set κ := c * m.real univ * ‖x‖ ^ 2 with hκ
  have key : ∀ t ∈ Since, t < 1 → κ * -Real.log t ≤ ‖v t - (Complex.I * β t) • x‖ * ‖v 1 - (Complex.I * β 1) • x‖ := fun t ht t1 => by
    have := Unsharp.relation w _ _ (rate t ht) (rate 1 since_one) (β t) (β 1)
    rw [sizes l o1 grow, div_one, abs_mul, abs_mul, abs_of_pos c0, abs_of_pos M0, abs_of_neg (Real.log_neg ht t1)] at this
    refine le_trans (le_of_eq ?_) this
    rw [hκ]; ring
  set S := ‖v 1 - (Complex.I * β 1) • x‖
  have S0 : 0 ≤ S := norm_nonneg _
  refine ⟨Real.exp (-((|C| + 1) * (S + 1) / κ)), Real.exp_pos _, fun t ht small => ?_⟩
  have ht : 0 < t := ht
  have h₁ := Real.log_lt_log ht small
  rw [Real.log_exp] at h₁
  have p : 0 < (|C| + 1) * (S + 1) / κ := by positivity
  have t1 : t < 1 := (Real.log_neg_iff ht).mp (by linarith)
  have h₂ := key t ht t1
  have h₃ : (|C| + 1) * (S + 1) < κ * -Real.log t := by
    have := mul_lt_mul_of_pos_left (show (|C| + 1) * (S + 1) / κ < -Real.log t by linarith) κ0
    rwa [mul_div_cancel₀ _ κ0.ne'] at this
  by_contra no
  push_neg at no
  have h₄ := mul_le_mul (no.trans (le_abs_self C)) (show S ≤ S + 1 by linarith) S0 (abs_nonneg C)
  nlinarith [abs_nonneg C]

#print axioms constraints
#print axioms total
#print axioms tells
#print axioms only
#print axioms age
#print axioms still
#print axioms rescaled
#print axioms root
#print axioms turning
#print axioms origin
#print axioms beginning
#print axioms begins
#print axioms sizes
#print axioms lost
end Bang
