import Named

/- Which place at one time is the same place at another time? Nature does not say so either. One may name the places by observers who move, each of them with a name `y`, and ask every one of them for the value of the wave where he is when the moment comes. Then other questions count as the same. Here it is shown that this does not change what is later, if the observers are not faster than light (`crosses`, `order`). That no observer may be faster than light is not an extra rule. If the names of the places move faster than light, the energy that a question adds takes negative values at that place, so there is no lowest one (`drift`). -/
namespace Observers
open Set Filter Topology MeasureTheory Ripples
open scoped InnerProductSpace

variable {Y : Type*} [MetricSpace Y] {I : Set ℝ} {o : ℝ} {𝒮 : Set (Y → ℝ)} {N : Type*} {X : ℝ → N → Y} {mo : Moment I o 𝒮 → N → ℝ}

/-- **Observers.** At the time `t` the observer `y` is at the place `X t y`. Nobody is faster than light (`slow`), and there is somebody at every place at all times (`all`). On the moment `T`, the observer `y` meets the moment at the time `mo T y` (`meets`). -/
structure Moves (I : Set ℝ) (o : ℝ) (𝒮 : Set (Y → ℝ)) (X : ℝ → N → Y) (mo : Moment I o 𝒮 → N → ℝ) : Prop where
  slow : ∀ y, ∀ t ∈ I, ∀ s ∈ I, dist (X t y) (X s y) ≤ |t - s|
  all : ∀ t ∈ I, ∀ x, ∃ y, X t y = x
  inn : ∀ T y, mo T y ∈ I
  meets : ∀ T y, T.1.1 (X (mo T y) y) = mo T y

/-- **Every observer meets every moment.** -/
theorem clocks (cI : I.OrdConnected) (slow : ∀ y, ∀ t ∈ I, ∀ s ∈ I, dist (X t y) (X s y) ≤ |t - s|) (all : ∀ t ∈ I, ∀ x, ∃ y, X t y = x) (ho : o ∈ I) : ∃ mo : Moment I o 𝒮 → N → ℝ, Moves I o 𝒮 X mo := by
  have ex : ∀ (T : Moment I o 𝒮) (y : N), ∃ t ∈ I, T.1.1 (X t y) = t := fun T y => by
    -- All times that the moment shows are between two times of the stretch `I`.
    obtain ⟨C, hC, z⟩ := T.1.2.2.2
    have cK : IsCompact (insert o (T.1.1 '' C)) := (hC.image (cont T)).insert o
    have inK : ∀ x, T.1.1 x ∈ insert o (T.1.1 '' C) := fun x => by
      by_cases h : x ∈ C
      · exact Or.inr ⟨x, h, rfl⟩
      · exact Or.inl (z x h)
    have sub : insert o (T.1.1 '' C) ⊆ I := insert_subset ho (by rintro - ⟨x, -, rfl⟩; exact T.1.2.1 x)
    obtain ⟨a, aK, ha⟩ := cK.exists_isLeast ⟨o, mem_insert _ _⟩
    obtain ⟨b, bK, hb⟩ := cK.exists_isGreatest ⟨o, mem_insert _ _⟩
    have ab : a ≤ b := ha bK
    have inI : ∀ t ∈ Icc a b, t ∈ I := fun t ht => cI.out (sub aK) (sub bK) ht
    have cp : ContinuousOn (fun t => X t y) (Icc a b) := Metric.continuousOn_iff.mpr fun t ht ε ε0 => ⟨ε, ε0, fun s hs h => (slow y s (inI s hs) t (inI t ht)).trans_lt (by rwa [Real.dist_eq] at h)⟩
    have cg : ContinuousOn (fun t => t - T.1.1 (X t y)) (Icc a b) := continuousOn_id.sub ((cont T).comp_continuousOn cp)
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc ab cg (show (0 : ℝ) ∈ Icc _ _ from ⟨sub_nonpos.mpr (ha (inK _)), sub_nonneg.mpr (hb (inK _))⟩)
    exact ⟨t, inI t ht, (sub_eq_zero.mp e).symm⟩
  choose mo h₁ h₂ using ex
  exact ⟨mo, slow, all, h₁, h₂⟩

/-- **The observers agree on what is later.** Every observer meets the moment `T` before the moment `U`, or at the same time, if and only if `T` is at no place later than `U`. -/
theorem crosses (v : Moves I o 𝒮 X mo) (T U : Moment I o 𝒮) : (∀ y, mo T y ≤ mo U y) ↔ ∀ x, T.1.1 x ≤ U.1.1 x := by
  -- On a moment that is less steep than light, the time changes less than the time that passes for an observer.
  have less : ∀ (T : Moment I o 𝒮) (y : N), ∀ t ∈ I, ∀ s ∈ I, t ≠ s → |T.1.1 (X t y) - T.1.1 (X s y)| < |t - s| := fun T y t ht s hs ne => by
    obtain ⟨-, ⟨k, k0, k1, sl⟩, -⟩ := T.1.2
    have p : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr ne)
    have h₁ := sl (X t y) (X s y)
    have h₂ := sl (X s y) (X t y)
    rw [dist_comm] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (v.slow y t ht s hs) k0
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  constructor
  · intro h x
    by_contra no
    push_neg at no
    obtain ⟨y, hy⟩ := v.all (U.1.1 x) (U.1.2.1 x) x
    have tI := U.1.2.1 x
    have same : mo U y = U.1.1 x := by
      by_contra ne
      have := less U y _ (v.inn U y) _ tI ne
      rw [v.meets, hy] at this
      exact lt_irrefl _ this
    have le := h y
    rw [same] at le
    rcases le.eq_or_lt with e | l
    · have := v.meets T y
      rw [e, hy] at this
      linarith
    · have := less T y _ tI _ (v.inn T y) l.ne'
      rw [v.meets, hy, abs_of_pos (sub_pos.mpr l)] at this
      linarith [le_abs_self (T.1.1 x - mo T y)]
  · intro h y
    by_contra no
    push_neg at no
    have := less U y _ (v.inn T y) _ (v.inn U y) no.ne'
    rw [v.meets, abs_of_pos (sub_pos.mpr no)] at this
    have h₁ := h (X (mo T y) y)
    rw [v.meets] at h₁
    linarith [le_abs_self (U.1.1 (X (mo T y) y) - mo U y)]

section order
variable [MeasurableSpace Y] [BorelSpace Y] {m : Measure Y} [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure] [MetricSpace N] [MeasurableSpace N] [BorelSpace N] {n : Measure N} [IsFiniteMeasureOnCompacts n] [n.IsOpenPosMeasure] {𝒯 : Set (N → ℝ)}
  {K Q Q₂ : Type*} [AddCommGroup K] [Module ℝ K] [AddCommGroup Q] [Module ℝ Q] [AddCommGroup Q₂] [Module ℝ Q₂] {see see' see'' : K → ℝ × Y → ℝ} {see₂ see₂' see₂'' : K → ℝ × N → ℝ} {σ μ : K →ₗ[ℝ] K →ₗ[ℝ] ℝ}
  {ask : Moment I o 𝒮 → Q ≃ₗ[ℝ] K} {push : Test 𝒮 → Q} {lapse : Moment I o 𝒮 → Y → ℝ} {ask₂ : Moment I o 𝒮 → Q₂ ≃ₗ[ℝ] K} {push₂ : Test 𝒯 → Q₂} {lapse₂ : Moment I o 𝒮 → N → ℝ} {L : ℝ}
  {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {W : K → J ≃ₗᵢ[ℂ] J} {Ω : J} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [MeasurableSpace Y] [BorelSpace Y] [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure] in
theorem allowed (w : Kicks.Weyl W σ) (e : Vacuum.Rest W μ Ω) {T U : Moment I o 𝒮} (h : ∃ c : ℝ → Moment I o 𝒮, c 0 = T ∧ c 1 = U ∧ ∀ s, ∃ v v' : K → V, Vacuum.Carries v v' σ μ (fun q t => ask (c t) q) s) : Drawn.After (field W ask) T U := by
  obtain ⟨c, ca, cb, hc⟩ := h
  exact Vacuum.allows (ι := ask) w e ca cb fun s => by
    obtain ⟨v, v', h⟩ := hc s
    exact ⟨_, Vacuum.flows h⟩

/-- **What is later does not depend on which places at two times count as the same.** The questions `ask` name the places by the places in space. The questions `ask₂` name them by observers who move, and may also multiply the wave by a factor. `see₂ h (t, y)` is what the observer `y` then finds at the time `t` if the wave is `h`, and `l₂` says that this, too, are waves with the textbook facts. Then the two systems of questions put the occasions in the same order. -/
theorem order [Nontrivial J] (v : Moves I o 𝒮 X mo) (S : Smooth 𝒮) (S₂ : Smooth 𝒯) (l : Waves I m see see' see'' σ ask push lapse) (l₂ : Advance.Waves I n mo see₂ see₂' see₂'' σ ask₂ push₂ lapse₂) (q : Advance.Family I mo L)
    (oI : IsOpen I) (cI : I.OrdConnected) (w : Kicks.Weyl W σ) (e : Vacuum.Rest W μ Ω)
    (way : ∀ T U : Moment I o 𝒮, (∀ x, T.1.1 x ≤ U.1.1 x) → ∃ c : ℝ → Moment I o 𝒮, c 0 = T ∧ c 1 = U ∧ ∀ s, ∃ v v' : K → V, Vacuum.Carries v v' σ μ (fun q t => ask (c t) q) s)
    (way₂ : ∀ T U : Moment I o 𝒮, (∀ x, T.1.1 x ≤ U.1.1 x) → ∃ c : ℝ → Moment I o 𝒮, c 0 = T ∧ c 1 = U ∧ ∀ s, ∃ v v' : K → V, Vacuum.Carries v v' σ μ (fun q t => ask₂ (c t) q) s)
    (T U : Moment I o 𝒮) : Drawn.After (field W ask) T U ↔ Drawn.After (field W ask₂) T U := by
  constructor
  · exact fun h => allowed w e (way₂ T U (ahead S l oI cI w h))
  · exact fun h => allowed w e (way T U ((crosses v T U).mp (Advance.ahead S₂ l₂ q oI cI w h)))

end order

/-- **The names of places may move as fast as light and not faster.** Look at one place of a moment with the slope `b`. The wave has the rate `r` in the time and the slope `s` along the moment. `R` is the size of space there. The names of the places move at the speed `v`. So the energy that a question adds on the way has two parts: the energy of the wave, times `1 - v * b`, and `v` times its momentum, times the slope. It is not negative for all waves if and only if `v` is at most the speed of light, which is one. -/
theorem drift {R b v : ℝ} (R0 : 0 < R) (b1 : |b| < 1) : (∀ r s : ℝ, 0 ≤ (1 - v * b) * (R / 2 * ((1 - b ^ 2) * r ^ 2 + s ^ 2)) + v * s * (R * ((1 - b ^ 2) * r + b * s))) ↔ |v| ≤ 1 := by
  have b2 : 0 < 1 - b ^ 2 := by nlinarith [abs_lt.mp b1, sq_abs b, abs_nonneg b]
  have e : ∀ r s : ℝ, (1 - v * b) * (R / 2 * ((1 - b ^ 2) * r ^ 2 + s ^ 2)) + v * s * (R * ((1 - b ^ 2) * r + b * s)) = R / 2 * ((1 - v * b) * (1 - b ^ 2) * r ^ 2 + 2 * (v * (1 - b ^ 2)) * r * s + (1 + v * b) * s ^ 2) := fun r s => by ring
  constructor
  · intro h
    by_contra no
    push_neg at no
    have v2 : 1 < v ^ 2 := by nlinarith [sq_abs v, abs_nonneg v]
    have d : (1 - b ^ 2) * (1 - v ^ 2) < 0 := mul_neg_of_pos_of_neg b2 (by linarith)
    rcases le_total 0 (v * b) with p | p
    · have := h (1 + v * b) (-(v * (1 - b ^ 2)))
      rw [e, show (1 - v * b) * (1 - b ^ 2) * (1 + v * b) ^ 2 + 2 * (v * (1 - b ^ 2)) * (1 + v * b) * -(v * (1 - b ^ 2)) + (1 + v * b) * (-(v * (1 - b ^ 2))) ^ 2 = (1 + v * b) * ((1 - b ^ 2) * (1 - v ^ 2)) by ring] at this
      nlinarith [mul_neg_of_pos_of_neg (show 0 < 1 + v * b by linarith) d]
    · have := h (-(v * (1 - b ^ 2))) ((1 - v * b) * (1 - b ^ 2))
      rw [e, show (1 - v * b) * (1 - b ^ 2) * (-(v * (1 - b ^ 2))) ^ 2 + 2 * (v * (1 - b ^ 2)) * -(v * (1 - b ^ 2)) * ((1 - v * b) * (1 - b ^ 2)) + (1 + v * b) * ((1 - v * b) * (1 - b ^ 2)) ^ 2 = (1 - v * b) * (1 - b ^ 2) * ((1 - b ^ 2) * (1 - v ^ 2)) by ring] at this
      nlinarith [mul_neg_of_pos_of_neg (mul_pos (show 0 < 1 - v * b by linarith) b2) d]
  · intro h r s
    have vb : |v * b| < 1 := by rw [abs_mul]; nlinarith [abs_nonneg v, abs_nonneg b]
    have A : 0 < (1 - v * b) * (1 - b ^ 2) := mul_pos (by linarith [(abs_lt.mp vb).2]) b2
    have v2 : v ^ 2 ≤ 1 := by nlinarith [sq_abs v, abs_nonneg v]
    rw [e]
    refine mul_nonneg (by linarith) (nonneg_of_mul_nonneg_right ?_ A)
    rw [show (1 - v * b) * (1 - b ^ 2) * ((1 - v * b) * (1 - b ^ 2) * r ^ 2 + 2 * (v * (1 - b ^ 2)) * r * s + (1 + v * b) * s ^ 2) = ((1 - v * b) * (1 - b ^ 2) * r + v * (1 - b ^ 2) * s) ^ 2 + (1 - b ^ 2) * (1 - v ^ 2) * s ^ 2 by ring]
    have := mul_nonneg b2.le (show 0 ≤ 1 - v ^ 2 by linarith)
    positivity

#print axioms clocks
#print axioms crosses
#print axioms order
#print axioms drift
end Observers
