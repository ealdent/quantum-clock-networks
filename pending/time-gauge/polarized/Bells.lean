import Behind
import Emergent
import Observe

/- **Any smooth haze will do.** A recipe for the metric is moved in time as a whole and averaged with a weight. If the weight is a smooth function of complex times in a strip wider than half a unit, and dies out there, then the result is a state. This holds for bell curves of every width. -/
namespace Bells
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Trains Plans Behind
open Carry (plain)
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace

variable {ε p q : ℝ}

/-- To move the waves in time is to move the state the other way. -/
theorem time_back (Ψ : Space) (s : ℝ) (w : Word Place) : ⟪time s Ψ, into (state (word w))⟫_ℂ = ⟪Ψ, into (state (word (Shift.carried (later (-s)) w)))⟫_ℂ := by
  have a : into (state (word (Shift.carried (later (-s)) w))) = time (-s) (into (state (word w))) := by
    refine Eq.trans ?_ (time_into (-s) _).symm
    refine congrArg into ?_
    refine Eq.trans ?_ (pass_eq (-s) _).symm
    rw [move_state, shift_word]
  have b : into (state (word w)) = time s (time (-s) (into (state (word w)))) := by rw [← time_add, add_neg_cancel, time_zero]
  rw [a]
  conv_lhs => rw [b]
  exact (time s).inner_map_map _ _

/-- **From one haze to all smooth ones.** Let `Ψ` be the state that belongs to a recipe behind the haze `ε`. Let `f` be a weight that is smooth for complex times with imaginary parts from zero to `ε`, and dies out there. Then a state belongs to the average of the recipe with the weight `f`. -/
theorem tuned (e0 : 0 ≤ ε) (A : Plan p q) (Ψ : Space) (h : ∀ w : Word Place, ⟪Ψ, into (state (word w))⟫_ℂ = value A (shiftBy ε (plain w))) {f : ℂ → ℂ} {D : ℝ → ℝ} (smooth : DifferentiableOn ℂ f {ζ | 0 ≤ ζ.im ∧ ζ.im ≤ ε}) (Di : Integrable D)
    (Dz : ∀ s : ℕ → ℝ, (∀ n, |s n| = n) → Tendsto (fun n => D (s n)) atTop (𝓝 0)) (low : ∀ x y : ℝ, 0 ≤ y → y ≤ ε → ‖f (x + y * Complex.I)‖ ≤ D x) :
    ∃ Φ : Space, ∀ w : Word Place, (∀ l ∈ w, 1 < l.1.1.1.re) → ⟪Φ, into (state (word w))⟫_ℂ = ∫ s : ℝ, f s * value A (shiftBy (-(s * Complex.I)) (plain w)) := by
  have cf : Continuous fun x : ℝ => f (x + ε * Complex.I) := smooth.continuousOn.comp_continuous (by fun_prop) fun x => by simp [e0]
  have int : Integrable fun x : ℝ => conj (f (x + ε * Complex.I)) • time x Ψ := by
    refine (Di.mul_const ‖Ψ‖).mono' ((Complex.continuous_conj.comp cf).smul (Emergent.world.cont Ψ)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [norm_smul, RCLike.norm_conj, (time x).norm_map]
    exact mul_le_mul_of_nonneg_right (low x ε e0 le_rfl) (norm_nonneg _)
  refine ⟨∫ x : ℝ, conj (f (x + ε * Complex.I)) • time x Ψ, fun w hw => ?_⟩
  obtain ⟨δ, d0, sm, C, bound⟩ := moved A w hw
  have C0 : 0 ≤ C := (norm_nonneg _).trans (bound 0 le_rfl)
  let H : ℂ → ℂ := fun ζ => f ζ * value A (shiftBy (-(ζ * Complex.I)) (plain w))
  have up := (Haze.lift (H := H) (D := fun x => D x * C) (Di.mul_const C) (fun s hs => by simpa using (Dz s hs).mul_const C) e0 (smooth.mul (sm.mono fun ζ hζ => by
    have : 0 ≤ ζ.im := hζ.1
    show -δ < ζ.im
    linarith)) fun x y y0 y1 => by
      rw [show ‖H (x + y * Complex.I)‖ = ‖f (x + y * Complex.I)‖ * ‖value A (shiftBy (-(((x : ℂ) + y * Complex.I) * Complex.I)) (plain w))‖ from norm_mul _ _]
      exact mul_le_mul (low x y y0 y1) (bound _ (by simpa using y0)) (norm_nonneg _) ((norm_nonneg _).trans (low x y y0 y1))).2.2
  refine Eq.trans ?_ up.symm
  rw [← inner_conj_symm, ← integral_inner int, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [inner_conj_symm, inner_smul_left, Complex.conj_conj, time_back, h]
  refine congrArg (fun v => f (x + ε * Complex.I) * value A v) ?_
  rw [plain, Shift.carried, shiftBy, shiftBy, plain, List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun l _ => Prod.ext (Prod.ext ?_ rfl) rfl
  show l.1.1.1 + ((-x : ℝ) : ℂ) * Complex.I + ε = l.1.1.1 + -((x + ε * Complex.I) * Complex.I)
  push_cast
  linear_combination (ε : ℂ) * Complex.I_mul_I

/-- **Behind a bell curve every recipe gives a state**, however narrow the bell curve is. -/
theorem bell {b : ℝ} (hb : 0 < b) (c : ℝ) (A : Plan p q) (true : True A) (N : ℕ) (few : ∀ n, N ≤ n → ∀ t, A.G n t = 0) :
    ∃ Φ : Space, ∀ w : Word Place, (∀ l ∈ w, 1 < l.1.1.1.re) → ⟪Φ, into (state (word w))⟫_ℂ = ∫ s : ℝ, (Window.bell b c s : ℂ) * value A (shiftBy (-(s * Complex.I)) (plain w)) := by
  obtain ⟨Ψ, h⟩ := behind_finite (by norm_num : (1 : ℝ) / 2 < 1) A true N few
  have far : ∀ s : ℕ → ℝ, (∀ n, |s n| = n) → Tendsto (fun n => Real.exp b * Window.bell b c (s n)) atTop (𝓝 0) := fun s hs => by
    have t : Tendsto s atTop (comap (fun x : ℝ => |x|) atTop) := tendsto_comap_iff.mpr (tendsto_natCast_atTop_atTop.congr fun n => (hs n).symm)
    simpa using ((Window.bell_far hb c).comp t).const_mul (Real.exp b)
  obtain ⟨Φ, hΦ⟩ := tuned zero_le_one A Ψ h (f := Observe.bellC b c) (D := fun x => Real.exp b * Window.bell b c x) (Observe.bellC_smooth b c).differentiableOn ((Window.bell_integrable hb c).const_mul _) far fun x y y0 y1 => Observe.bellC_low hb c x y0 y1
  refine ⟨Φ, fun w hw => (hΦ w hw).trans ?_⟩
  simp only [Observe.bellC_real]

#print axioms time_back
#print axioms tuned
#print axioms bell
end Bells
