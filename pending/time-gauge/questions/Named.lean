import Ripples
import Unmoved

/- Which question at one time is the same question as which one at another time? One may ask for the value of a wave `ψ` at both times. One may also ask for `f ψ`, where `f` is any positive factor that changes with the time and the place, for example because lengths are measured in another unit at each time. Then the "same" question at a later time is another one. This choice is not found in nature. Here it is shown that the time does not depend on it: the questions about `f ψ` have all that the theorems on waves ask for (`scaled`), so they put the occasions in the same order, and have the same spacetime as their only account (`order`, `accounts`). The names of the other questions can always be chosen such that no question draws energy without limit (`squares`, `partner`). But whether the states move does depend on the choice. If the spread of short waves changes in time for `ψ`, at most one factor that is the same at all places can allow a motion (`moves`). -/
namespace Named
open Set Filter Topology MeasureTheory Ripples
open scoped InnerProductSpace

variable {Y : Type*} [MetricSpace Y] {I : Set ℝ} {o : ℝ} {𝒮 : Set (Y → ℝ)} [MeasurableSpace Y] [BorelSpace Y] {m : Measure Y} {K Q Q₂ : Type*} [AddCommGroup K] [Module ℝ K] [AddCommGroup Q] [Module ℝ Q] [AddCommGroup Q₂] [Module ℝ Q₂]
  {see see' see'' : K → ℝ × Y → ℝ} {σ μ : K →ₗ[ℝ] K →ₗ[ℝ] ℝ} {ask : Moment I o 𝒮 → Q ≃ₗ[ℝ] K} {push : Test 𝒮 → Q} {ask₂ : Moment I o 𝒮 → Q₂ ≃ₗ[ℝ] K} {push₂ : Test 𝒮 → Q₂} {lapse : Moment I o 𝒮 → Y → ℝ} {f f' f'' : ℝ × Y → ℝ}

/-- A positive factor that changes smoothly with the time and the place. `f'` and `f''` are its rates in the time. -/
structure Factor (I : Set ℝ) (o : ℝ) (𝒮 : Set (Y → ℝ)) (f f' f'' : ℝ × Y → ℝ) : Prop where
  pos : ∀ t ∈ I, ∀ x, 0 < f (t, x)
  first : ∀ x, ∀ t ∈ I, HasDerivAt (fun t => f (t, x)) (f' (t, x)) t
  second : ∀ x, ∀ t ∈ I, HasDerivAt (fun t => f' (t, x)) (f'' (t, x)) t
  joint : ContinuousOn f (I ×ˢ univ) ∧ ContinuousOn f' (I ×ˢ univ) ∧ ContinuousOn f'' (I ×ˢ univ)
  along : ∀ T : Moment I o 𝒮, (fun x => f (T.1.1 x, x)) ∈ 𝒮 ∧ (fun x => f' (T.1.1 x, x)) ∈ 𝒮

/-- What is used of the waves here, beyond `Waves`. They change continuously (`joint`), and are smooth on every moment (`along`). At any event two waves that are zero there may start with rates that do not keep step (`free`). For every event finitely many waves are enough to tell its time from all times that are not close to it, in this way: one of them is one at the event, and not positive at the other times and the places around (`tells`). -/
structure More (I : Set ℝ) (o : ℝ) (𝒮 : Set (Y → ℝ)) (see see' see'' : K → ℝ × Y → ℝ) : Prop where
  joint : ∀ h, ContinuousOn (see h) (I ×ˢ univ) ∧ ContinuousOn (see' h) (I ×ˢ univ)
  along : ∀ h (T : Moment I o 𝒮), (fun x => see h (T.1.1 x, x)) ∈ 𝒮
  free : ∀ t ∈ I, ∀ x, ∃ h k, see h (t, x) = 0 ∧ see k (t, x) = 0 ∧ 0 < see' h (t, x) * see'' k (t, x) - see' k (t, x) * see'' h (t, x)
  tells : ∀ t ∈ I, ∀ x, ∀ ε > 0, ∃ (F : Finset K) (r : ℝ), 0 < r ∧ ∀ s ∈ I, ε < |s - t| → ∃ h ∈ F, see h (t, x) = 1 ∧ ∀ u ∈ I, ∀ y, |u - s| ≤ r → dist y x ≤ r → see h (u, y) ≤ 0

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The weight `χ`, times the factor on the moment `T`. -/
def times (S : Smooth 𝒮) (c : Factor I o 𝒮 f f' f'') (T : Moment I o 𝒮) (χ : Test 𝒮) : Test 𝒮 :=
  ⟨fun x => f (T.1.1 x, x) * χ.1 x, S.mul _ (c.along T).1 _ χ.2.1, χ.2.2.mul_left⟩

omit [BorelSpace Y] in
/-- **The questions about `f ψ` have all that the theorems on waves ask for.** `ask₂` is any system of questions in which `push₂ χ` asks on every moment for the value of `f ψ` with the weight `χ`. The names of its other questions may be chosen freely. -/
theorem scaled (S : Smooth 𝒮) (add : ∀ g ∈ 𝒮, ∀ h ∈ 𝒮, (fun x => g x + h x) ∈ 𝒮) (l : Waves I m see see' see'' σ ask push lapse) (e : More I o 𝒮 see see' see'') (c : Factor I o 𝒮 f f' f'')
    (name : ∀ T χ, ask₂ T (push₂ χ) = ask T (push (times S c T χ))) :
    Waves I m (fun h p => f p * see h p) (fun h p => f' p * see h p + f p * see' h p) (fun h p => f'' p * see h p + 2 * (f' p * see' h p) + f p * see'' h p) σ ask₂ push₂ fun T x => f (T.1.1 x, x) * f (T.1.1 x, x) * lapse T x where
  first := fun h x t ht => (c.first x t ht).mul (l.first h x t ht)
  second := fun h x t ht => (((c.second x t ht).mul (l.first h x t ht)).add ((c.first x t ht).mul (l.second h x t ht))).congr_deriv (by ring)
  joint := fun h => ((c.joint.2.2.mul (e.joint h).1).add (continuousOn_const.mul (c.joint.2.1.mul (e.joint h).2))).add (c.joint.1.mul (l.joint h))
  along := fun h T => ⟨(S.cont _ (c.along T).1).mul (l.along h T).1, add _ (S.mul _ (c.along T).2 _ (e.along h T)) _ (S.mul _ (c.along T).1 _ (l.along h T).2)⟩
  pair := fun T χ h => by
    rw [name, l.pair]
    exact integral_congr_ae (Eventually.of_forall fun x => by show _ * (_ * _) = _ * _ * _; ring)
  rest := fun T χ x => by rw [name, l.rest, mul_zero]
  rate := fun T χ x => by
    rw [name, l.rest, l.rate, mul_zero, zero_add]
    show _ * (_ * (_ * _)) = _ * _ * _ * _; ring
  positive := fun T x => mul_pos (mul_pos (c.pos _ (inn T x) x) (c.pos _ (inn T x) x)) (l.positive T x)
  even := fun T => S.mul _ (S.mul _ (c.along T).1 _ (c.along T).1) _ (l.even T)
  free := fun t ht x => by
    obtain ⟨h, k, h0, k0, p⟩ := e.free t ht x
    refine ⟨h, k, ?_⟩
    have := mul_pos (mul_pos (c.pos t ht x) (c.pos t ht x)) p
    simp only [h0, k0, mul_zero, zero_add]
    linarith
  tells := fun t ht x ε ε0 => by
    obtain ⟨F, r, r0, hF⟩ := e.tells t ht x ε ε0
    refine ⟨F, f (t, x), r, c.pos t ht x, r0, fun s hs far => ?_⟩
    obtain ⟨h, hh, one, low⟩ := hF s hs far
    refine ⟨h, hh, Or.inr fun u hu y h₁ h₂ => ?_⟩
    rw [one, mul_one, sub_self]
    exact mul_nonpos_of_nonneg_of_nonpos (c.pos u hu y).le (low u hu y h₁ h₂)

section order
variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {W : K → J ≃ₗᵢ[ℂ] J} {Ω : J} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The order of time does not depend on which questions at two times count as the same.** By the energies of the questions about `ψ`, the occasion `U` is later than `T` if and only if it is later by the energies of the questions about `f ψ`. -/
theorem order [ProperSpace Y] [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure] [Nontrivial J] (S : Smooth 𝒮) (add : ∀ g ∈ 𝒮, ∀ h ∈ 𝒮, (fun x => g x + h x) ∈ 𝒮) (fine : Even.Fine fun T : Moment I o 𝒮 => T.1) (l : Waves I m see see' see'' σ ask push lapse) (more : More I o 𝒮 see see' see'') (c : Factor I o 𝒮 f f' f'')
    (name : ∀ T χ, ask₂ T (push₂ χ) = ask T (push (times S c T χ))) (oI : IsOpen I) (cI : I.OrdConnected) (ho : o ∈ I) (w : Kicks.Weyl W σ) (e : Vacuum.Rest W μ Ω)
    (way : ∀ T U : Moment I o 𝒮, (∀ x, T.1.1 x ≤ U.1.1 x) → ∃ c : ℝ → Moment I o 𝒮, c 0 = T ∧ c 1 = U ∧ ∀ s, ∃ v v' : K → V, Vacuum.Carries v v' σ μ (fun q t => ask (c t) q) s)
    (way₂ : ∀ T U : Moment I o 𝒮, (∀ x, T.1.1 x ≤ U.1.1 x) → ∃ c : ℝ → Moment I o 𝒮, c 0 = T ∧ c 1 = U ∧ ∀ s, ∃ v v' : K → V, Vacuum.Carries v v' σ μ (fun q t => ask₂ (c t) q) s)
    (T U : Moment I o 𝒮) : Drawn.After (field W ask) T U ↔ Drawn.After (field W ask₂) T U :=
  ((account S fine l oI cI ho w e way).order T U).trans ((account S fine (scaled S add l more c name) oI cI ho w e way₂).order T U).symm

omit [AddCommGroup Q] [Module ℝ Q] [AddCommGroup Q₂] [Module ℝ Q₂] in
/-- **So the two systems of questions have the same accounts**, whatever the spacetime and its moments are. -/
theorem accounts {R M : Type*} [TopologicalSpace M] [PartialOrder M] {P : R → Set M} {E : R → Q → J →L[ℂ] J} {E₂ : R → Q₂ → J →L[ℂ] J} (h : ∀ a b, Drawn.After E a b ↔ Drawn.After E₂ a b) : Drawn.Account E P ↔ Drawn.Account E₂ P :=
  ⟨fun a => ⟨a.moments, fun r t => (h r t).symm.trans (a.order r t)⟩, fun a => ⟨a.moments, fun r t => (h r t).trans (a.order r t)⟩⟩

end order

/-- **The energy that the questions about `f ψ` add is a sum of squares.** Look at one place of a moment with the slope `b`. The wave has the value `ψ`, the rate `r` in the time, and the slope `s` along the moment. `R` is the size of space there, so the wave has the energy `R / 2 * ((1 - b ^ 2) * r ^ 2 + s ^ 2)` and the momentum `R * ((1 - b ^ 2) * r + b * s)`. With the factor `f` the questions change on the way, also because `f` changes, at the rate `a * f`. Let the partner of `f ψ` be the momentum over `f`, plus `κ` times `f ψ`, and let `κ` change at the rate `k`. The energy then has two more terms. It is a sum of squares if `k` is at most `- R * a ^ 2 / f ^ 2`. -/
theorem squares {R b r s ψ f a k : ℝ} (R0 : 0 ≤ R) (b1 : |b| ≤ 1) (hk : R * a ^ 2 ≤ -k * f ^ 2) :
    R / 2 * ((1 - b ^ 2) * r ^ 2 + s ^ 2) + a * ψ * (R * ((1 - b ^ 2) * r + b * s)) - k / 2 * (f * ψ) ^ 2 =
      R / 2 * ((1 - b ^ 2) * (r + a * ψ) ^ 2 + (s + b * (a * ψ)) ^ 2) + (-k * f ^ 2 - R * a ^ 2) / 2 * ψ ^ 2 ∧
    0 ≤ R / 2 * ((1 - b ^ 2) * r ^ 2 + s ^ 2) + a * ψ * (R * ((1 - b ^ 2) * r + b * s)) - k / 2 * (f * ψ) ^ 2 := by
  have e : R / 2 * ((1 - b ^ 2) * r ^ 2 + s ^ 2) + a * ψ * (R * ((1 - b ^ 2) * r + b * s)) - k / 2 * (f * ψ) ^ 2 =
      R / 2 * ((1 - b ^ 2) * (r + a * ψ) ^ 2 + (s + b * (a * ψ)) ^ 2) + (-k * f ^ 2 - R * a ^ 2) / 2 * ψ ^ 2 := by ring
  have b2 : 0 ≤ 1 - b ^ 2 := by nlinarith [abs_le.mp b1, sq_abs b, abs_nonneg b]
  refine ⟨e, e ▸ ?_⟩
  have h₁ : 0 ≤ (1 - b ^ 2) * (r + a * ψ) ^ 2 + (s + b * (a * ψ)) ^ 2 := by positivity
  have h₂ : 0 ≤ (-k * f ^ 2 - R * a ^ 2) / 2 := by linarith
  positivity

/-- **Such a partner exists for every positive factor `f`**, at each place. `R` is the size of space there, and `f'` the rate of `f`. -/
theorem partner {I : Set ℝ} (oI : IsOpen I) (cI : I.OrdConnected) {t₀ : ℝ} (h₀ : t₀ ∈ I) {f f' R : ℝ → ℝ} (pos : ∀ t ∈ I, 0 < f t) (cf : ContinuousOn f I) (cf' : ContinuousOn f' I) (cR : ContinuousOn R I) :
    ∃ κ k : ℝ → ℝ, ∀ t ∈ I, HasDerivAt κ (k t) t ∧ R t * (f' t / f t) ^ 2 ≤ -k t * f t ^ 2 := by
  let g : ℝ → ℝ := fun t => -(R t * (f' t / f t) ^ 2 / f t ^ 2)
  have cg : ContinuousOn g I := ((cR.mul ((cf'.div cf fun t ht => (pos t ht).ne').pow 2)).div (cf.pow 2) fun t ht => (pow_pos (pos t ht) 2).ne').neg
  refine ⟨fun t => ∫ s in t₀..t, g s, g, fun t ht => ⟨?_, ?_⟩⟩
  · exact intervalIntegral.integral_hasDerivAt_right ((cg.mono (cI.uIcc_subset h₀ ht)).intervalIntegrable) (cg.stronglyMeasurableAtFilter oI t ht) (cg.continuousAt (oI.mem_nhds ht))
  · show _ ≤ - -(R t * (f' t / f t) ^ 2 / f t ^ 2) * f t ^ 2
    rw [neg_neg, div_mul_cancel₀ _ (pow_pos (pos t ht) 2).ne']

section motion
variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {W : K → J ≃ₗᵢ[ℂ] J} {Ω : J}

/-- Questions about shorter and shorter waves, all multiplied by the number `r`. -/
theorem larger {h : ℕ → K} {a : ℝ} (F : Unmoved.Fades σ μ h a) (r : ℝ) : Unmoved.Fades σ μ (fun n => r • h n) (r ^ 2 * a) where
  kick := fun g => by simpa using (F.kick g).const_mul r
  spread := fun g => by simpa using (F.spread g).const_mul r
  own := by
    have := F.own.const_mul (r ^ 2)
    refine this.congr fun n => ?_
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

variable {R : Type*} {ι : R → Q ≃ₗ[ℝ] K} {ι₂ : R → Q₂ ≃ₗ[ℝ] K}

/-- **Whether the states move does depend on which questions count as the same.** On the occasions `r` and `t` the questions `χ n` about `ψ` have the spreads `a` and `b`, for shorter and shorter waves. The questions `χ₂ n` ask for `g` times this on the occasion `r`, and for `k` times this on the occasion `t`. If a motion of the states takes the second questions from the occasion `r` to the occasion `t`, then `g ^ 2 * a` is `k ^ 2 * b`. So if the spread changes, at most one factor can allow a motion, up to a constant. -/
theorem moves [Nontrivial J] (w : Kicks.Weyl W σ) (e : Vacuum.Rest W μ Ω) {r t : R} {χ : ℕ → Q} {χ₂ : ℕ → Q₂} {g k a b : ℝ} (at_r : ∀ n, ι₂ r (χ₂ n) = g • ι r (χ n)) (at_t : ∀ n, ι₂ t (χ₂ n) = k • ι t (χ n))
    (fade_r : Unmoved.Fades σ μ (fun n => ι r (χ n)) a) (fade_t : Unmoved.Fades σ μ (fun n => ι t (χ n)) b)
    (l : Upward.Later (fun r q => (W (ι₂ r q)).toContinuousLinearEquiv.toContinuousLinearMap) r t) : g ^ 2 * a = k ^ 2 * b := by
  by_contra ne
  refine Unmoved.not_later (ι := ι₂) (χ := χ₂) w e ?_ ?_ ne l
  · simp only [at_r]; exact larger fade_r _
  · simp only [at_t]; exact larger fade_t _

end motion

#print axioms scaled
#print axioms order
#print axioms accounts
#print axioms squares
#print axioms partner
#print axioms moves
end Named
