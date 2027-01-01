import Awhile

/- For which questions is there a time at all, if the readings come without order and without numbers? -/
namespace Criterion
open Typical Untold Filter
open scoped InnerProductSpace Topology

variable {D J : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [NormedAddCommGroup J] [InnerProductSpace ℂ J]
variable {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ} {k : ℕ}

/-- The family does not come back: in the long run it differs from its first member by at least a fixed amount. -/
def Off {A : Type*} [NormedAddCommGroup A] (E : ℝ → A) : Prop := ∃ η > 0, ∃ T, ∀ t, T < |t| → η < ‖E t - E 0‖

section
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {E : ℝ → A} {E' : A}

omit [NormedSpace ℝ A] in
/-- In a family that is moved along evenly and does not come back, only members at nearby times are close to each other. -/
theorem away (moved : ∀ x y, ‖E x - E y‖ = ‖E (x - y) - E 0‖) (co : Continuous E) (f : Off E) : ∀ ε > 0, ∃ δ > 0, ∀ x, ‖E x - E 0‖ < δ → |x| < ε := by
  intro ε e
  have once : ∀ a, E a = E 0 → a = 0 := fun a h => by
    by_contra a0
    obtain ⟨η, η0, T, hT⟩ := f
    have all : ∀ n : ℕ, E (n * a) = E 0 := fun n => by
      induction n with
      | zero => rw [Nat.cast_zero, zero_mul]
      | succ n i =>
        have := moved ((n + 1 : ℕ) * a) (n * a)
        rw [show ((n + 1 : ℕ) : ℝ) * a - n * a = a by push_cast; ring, h, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at this
        rw [this, i]
    obtain ⟨n, hn⟩ := exists_nat_gt (T / |a|)
    rw [div_lt_iff₀ (abs_pos.mpr a0)] at hn
    have := hT (n * a) (by rwa [abs_mul, Nat.abs_cast])
    rw [all, sub_self, norm_zero] at this
    exact lt_asymm this η0
  obtain ⟨η, η0, T, hT⟩ := f
  -- Between `ε` and `T` the difference has a smallest value, and this is not zero.
  let B : Set ℝ := {x | ε ≤ |x|} ∩ Metric.closedBall 0 T
  have cB : IsCompact B := (isCompact_closedBall 0 T).inter_left (isClosed_le continuous_const continuous_abs)
  have cf : Continuous fun x => ‖E x - E 0‖ := (co.sub continuous_const).norm
  have out : ∀ x, x ∉ B → ε ≤ |x| → η < ‖E x - E 0‖ := fun x n h => hT x (by
    by_contra q; push_neg at q
    exact n ⟨h, by rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero]⟩)
  by_cases ne : B.Nonempty
  · obtain ⟨x₀, h₀, mn⟩ := cB.exists_isMinOn ne cf.continuousOn
    have p : 0 < ‖E x₀ - E 0‖ := norm_pos_iff.mpr fun z => by
      have h : ε ≤ |x₀| := h₀.1
      rw [once x₀ (sub_eq_zero.mp z), abs_zero] at h
      linarith
    refine ⟨min η ‖E x₀ - E 0‖, lt_min η0 p, fun x hx => ?_⟩
    by_contra q; push_neg at q
    by_cases i : x ∈ B
    · exact absurd (hx.trans_le (min_le_right _ _)) (not_lt.mpr (mn i))
    · exact absurd (hx.trans_le (min_le_left _ _)) (not_lt.mpr (out x i q).le)
  · refine ⟨η, η0, fun x hx => ?_⟩
    by_contra q; push_neg at q
    exact absurd hx (not_lt.mpr (out x (fun i => ne ⟨x, i⟩) q).le)

/-- **Exactly the families that do not come back have a time.** Let `E` be any family of questions, sharp or not, with any number of "yes" states, that changes smoothly and evenly. Take its members as a bare set, with the differences between
    them. There is a time that fits the differences if and only if the family does not come back. Then `t` fits, and every other time that fits is the same up to the zero point, the unit and the direction. -/
theorem family (moved : ∀ x y, ‖E x - E y‖ = ‖E (x - y) - E 0‖) (d : HasDerivAt E E' 0) {R : Type*} {t : R → ℝ} (bij : Function.Bijective t) :
    ((∃ κ t', Pace.Fits (fun a b => ‖E (t a) - E (t b)‖) κ t') ↔ Off E) ∧
      (Off E → (∃ κ, Pace.Fits (fun a b => ‖E (t a) - E (t b)‖) κ t) ∧ ∀ κ t', Pace.Fits (fun a b => ‖E (t a) - E (t b)‖) κ t' → ∃ a s : ℝ, s ≠ 0 ∧ ∀ r, t' r = a + s * t r) := by
  have near : ∀ δ > 0, ∃ η > 0, ∀ x y, |x - y| < η → ‖E x - E y‖ < δ := fun δ δ0 => by
    obtain ⟨η, η0, g⟩ := Metric.continuousAt_iff.mp d.continuousAt δ δ0
    exact ⟨η, η0, fun x y h => by rw [moved, ← dist_eq_norm]; exact g (by rwa [Real.dist_eq, sub_zero])⟩
  have cE : Continuous E := Metric.continuous_iff.mpr fun x ε ε0 => by
    obtain ⟨η, η0, g⟩ := near ε ε0
    exact ⟨η, η0, fun y hy => by rw [dist_eq_norm]; exact g y x (by rwa [← Real.dist_eq])⟩
  have fits : Off E → Pace.Fits (fun a b => ‖E (t a) - E (t b)‖) ‖E'‖ t := fun f => by
    refine Pace.clocks d ?_ moved (away moved cE f) bij
    rintro rfl
    obtain ⟨η, η0, T, hT⟩ := f
    have := hT (|T| + 1) (by rw [abs_of_pos (by positivity)]; linarith [le_abs_self T])
    rw [still moved d, sub_self, norm_zero] at this
    exact lt_asymm this η0
  refine ⟨⟨fun ⟨κ, t', f⟩ => ?_, fun f => ⟨_, t, fits f⟩⟩, fun f => ⟨⟨_, fits f⟩, fun κ t' g => ?_⟩⟩
  · obtain ⟨r, hr⟩ := bij.2.hasRightInverse
    -- The new time is a continuous function of the old one that takes no value twice.
    have co : Continuous fun x => t' (r x) := Metric.continuous_iff.mpr fun x ε ε0 => by
      obtain ⟨δ, δ0, h⟩ := f.small ε ε0
      obtain ⟨η, η0, g⟩ := near δ δ0
      exact ⟨η, η0, fun y hy => h (r y) (r x) (by show ‖E (t (r y)) - E (t (r x))‖ < δ; rw [hr, hr]; exact g y x (by rwa [← Real.dist_eq]))⟩
    have inj : Function.Injective fun x => t' (r x) := f.bij.1.comp hr.injective
    -- So far from `0` it stays away from its value at `0`.
    obtain ⟨m, m0, hm⟩ : ∃ m > 0, ∀ x, 1 < |x| → m ≤ |t' (r x) - t' (r 0)| := by
      have a : 0 < |t' (r 1) - t' (r 0)| := abs_pos.mpr (sub_ne_zero.mpr fun h => one_ne_zero (inj h))
      have b : 0 < |t' (r (-1)) - t' (r 0)| := abs_pos.mpr (sub_ne_zero.mpr fun h => neg_ne_zero.mpr one_ne_zero (inj h))
      refine ⟨min _ _, lt_min a b, fun x hx => ?_⟩
      rcases co.strictMono_of_inj inj with mo | mo <;> rcases lt_abs.mp hx with p | p
      · have h₁ := mo (show (0 : ℝ) < 1 by norm_num); have h₂ := mo p; dsimp only at h₁ h₂
        refine (min_le_left _ _).trans ?_
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
      · have h₁ := mo (show (-1 : ℝ) < 0 by norm_num); have h₂ := mo (show x < -1 by linarith); dsimp only at h₁ h₂
        refine (min_le_right _ _).trans ?_
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
      · have h₁ := mo (show (0 : ℝ) < 1 by norm_num); have h₂ := mo p; dsimp only at h₁ h₂
        refine (min_le_left _ _).trans ?_
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
      · have h₁ := mo (show (-1 : ℝ) < 0 by norm_num); have h₂ := mo (show x < -1 by linarith); dsimp only at h₁ h₂
        refine (min_le_right _ _).trans ?_
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
    obtain ⟨δ, δ0, h⟩ := f.small m m0
    refine ⟨δ / 2, half_pos δ0, 1, fun x hx => ?_⟩
    by_contra n
    push_neg at n
    have := h (r x) (r 0) (by show ‖E (t (r x)) - E (t (r 0))‖ < δ; rw [hr, hr]; linarith)
    linarith [hm x hx]
  · obtain ⟨a, s, hs, e⟩ := Pace.one_time (fits f) g
    have p : 0 < ‖E'‖ / κ := div_pos (fits f).pos g.pos
    exact ⟨a, s, by rcases hs with h | h <;> rw [h] <;> [exact p.ne'; exact (neg_lt_zero.mpr p).ne], e⟩

end

/-- **Exactly the questions that do not come back have a time.** Take the questions that a symmetry makes of one question with finitely many "yes" states, as a bare set, with the differences between them. There is a time that fits the
    differences if and only if the question does not come back. -/
theorem exactly (w : World V ι U H ψ) (c : Fin k → D) {R : Type*} {t : R → ℝ} (bij : Function.Bijective t) :
    (∃ κ t', Pace.Fits (fun a b => ‖asked V ι c (t a) - asked V ι c (t b)‖) κ t') ↔ Far V ι c := by
  obtain ⟨E', d⟩ := smooth w c
  exact (family (moved w c) d bij).1

#print axioms away
#print axioms family
#print axioms exactly
end Criterion
