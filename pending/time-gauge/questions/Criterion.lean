import Awhile

/- For which questions is there a time at all, if the readings come without order and without numbers? -/
namespace Criterion
open Typical Untold Filter
open scoped InnerProductSpace Topology

variable {D J : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [NormedAddCommGroup J] [InnerProductSpace ℂ J]
variable {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ} {k : ℕ}

/-- **Exactly the questions that do not come back have a time.** Take the questions that a symmetry makes of one question, as a bare set, with the differences between them. There is a time that fits the differences if and only if the
    question does not come back. -/
theorem exactly (w : World V ι U H ψ) (c : Fin k → D) {R : Type*} {t : R → ℝ} (bij : Function.Bijective t) :
    (∃ κ t', Pace.Fits (fun a b => ‖asked V ι c (t a) - asked V ι c (t b)‖) κ t') ↔ Far V ι c := by
  refine ⟨fun ⟨κ, t', f⟩ => ?_, fun l => ?_⟩
  · obtain ⟨r, hr⟩ := bij.2.hasRightInverse
    obtain ⟨E', d⟩ := smooth w c
    -- The new time is a continuous function of the old one that takes no value twice.
    have co : Continuous fun x => t' (r x) := Metric.continuous_iff.mpr fun x ε ε0 => by
      obtain ⟨δ, δ0, h⟩ := f.small ε ε0
      obtain ⟨η, η0, g⟩ := Metric.continuousAt_iff.mp d.continuousAt δ δ0
      refine ⟨η, η0, fun y hy => h (r y) (r x) ?_⟩
      show ‖asked V ι c (t (r y)) - asked V ι c (t (r x))‖ < δ
      rw [hr, hr, moved w, ← dist_eq_norm]
      exact g (by rwa [Real.dist_eq, sub_zero, ← Real.dist_eq])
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
    have := h (r x) (r 0) (by show ‖asked V ι c (t (r x)) - asked V ι c (t (r 0))‖ < δ; rw [hr, hr]; linarith)
    linarith [hm x hx]
  · obtain ⟨⟨κ, f⟩, -⟩ := untold w l bij (Q := fun r => asked V ι c (t r)) fun _ => rfl
    exact ⟨κ, t, f⟩

#print axioms exactly
end Criterion
