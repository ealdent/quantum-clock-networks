import Bound
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/- The questions fix the time up to its direction. Is the direction a fact as well? It is, if the energy of the universe has a floor and no ceiling. -/
namespace Floor
open Carried Lawful Bound
open scoped InnerProductSpace

/-- A continuous group of numbers has a rate. -/
theorem rate {z : ℝ → ℂ} (c : Continuous z) (z0 : z 0 = 1) (add : ∀ s t, z (s + t) = z s * z t) : ∃ ζ, HasDerivAt z ζ 0 := by
  let F : ℝ → ℂ := fun x => ∫ s in (0 : ℝ)..x, z s
  have dF : ∀ x, HasDerivAt F (z x) x := fun x => intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  -- The mean value of `z` over some interval is not zero.
  obtain ⟨b, hb⟩ : ∃ b, F b ≠ 0 := by
    by_contra h; push_neg at h
    have := (dF 0).unique (by simpa only [funext h] using hasDerivAt_const (0 : ℝ) (0 : ℂ))
    rw [z0] at this; exact one_ne_zero this
  have e : ∀ t, z t = (F (t + b) - F t) / F b := fun t => by
    rw [eq_div_iff hb]
    have a : F (t + b) - F t = ∫ s in t..t + b, z s := intervalIntegral.integral_interval_sub_left (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)
    have : ∫ s in t..t + b, z s = ∫ s in (0 : ℝ)..b, z (s + t) := by rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm b t]
    rw [a, this, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => by simp only [add]; ring
  refine ⟨(z (0 + b) - z 0) / F b, ?_⟩
  have := (((dF (0 + b)).comp_add_const 0 b).sub (dF 0)).div_const (F b)
  exact (funext e : z = _) ▸ this

variable {J S : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [NormedAddCommGroup S] [InnerProductSpace ℂ S] {E : ℝ → J →ₗ[ℂ] J} {D : Set S} {P : ℝ → S →ₗᵢ[ℂ] J} {V : ℝ → J →ₗᵢ[ℂ] J}

/-- The state `x` of the universe has the mean energy `e`. The symmetry `V t = exp (-i t H)` changes it at the rate `y = -i H x`, so that `⟨x, H x⟩ = i ⟨x, y⟩`. -/
def Mean (V : ℝ → J →ₗᵢ[ℂ] J) (x : J) (e : ℝ) : Prop := ∃ y, HasDerivAt (fun t => V t x) y 0 ∧ e = (Complex.I * ⟪x, y⟫_ℂ).re

/-- **The direction of time is a fact.** Let only numbers commute with what the questions do to the rest, and let the questions reach the whole universe. Let the energy have a floor `b` and no ceiling. Then no
    change of description turns the questions into the same questions in the opposite order. -/
theorem one_way (q : Asks E) (r : Rule E D P) (whole : ∀ U : S →ₗ[ℂ] S, (∀ a, Seen E P a → ∀ u, U (a u) = a (U u)) → ∃ z : ℂ, ∀ u, U u = z • u) (m : Moves E V) (cont : ∀ x, Continuous fun t => V t x)
    (reach : Dense (Submodule.span ℂ {x | ∃ s u, x = P s u} : Set J)) {b : ℝ} (floor : ∀ x e, Mean V x e → b * ‖x‖ ^ 2 ≤ e) (open' : ∀ B : ℝ, ∃ x e, Mean V x e ∧ B * ‖x‖ ^ 2 < e) :
    ¬∃ W : J ≃ₗᵢ[ℂ] J, ∀ t x, W (E t x) = E (-t) (W x) := by
  rintro ⟨W, hW⟩
  have hW' : ∀ t x, W.symm (E t x) = E (-t) (W.symm x) := fun t x => W.injective (by rw [W.apply_symm_apply, hW, neg_neg, W.apply_symm_apply])
  -- The reversed symmetry moves the questions in the same way.
  let V' : ℝ → J →ₗᵢ[ℂ] J := fun t => W.toLinearIsometry.comp ((V (-t)).comp W.symm.toLinearIsometry)
  have v' : ∀ t x, V' t x = W (V (-t) (W.symm x)) := fun t x => rfl
  have m' : Moves E V' :=
    { none := fun x => by rw [v', neg_zero, m.none, W.apply_symm_apply]
      add := fun s t x => by rw [v', v', v', W.symm_apply_apply, ← m.add, neg_add]
      shift := fun t s x => by rw [v', v', hW', m.shift, hW, show -(-s + -t) = s + t by ring] }
  obtain ⟨z, -, hz⟩ := law_fixed q r whole m m'
  have all : ∀ t x, V' t x = z t • V t x := fun t x => by
    have : (fun x => V' t x) = fun x => z t • V t x := Continuous.ext_on reach (V' t).continuous ((V t).continuous.const_smul _) fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x h => obtain ⟨s, u, rfl⟩ := h; exact hz t s u
      | zero => simp
      | add x y _ _ a b => simp only [map_add, smul_add] at a b ⊢; rw [a, b]
      | smul c x _ a => simp only [map_smul] at a ⊢; rw [a, smul_comm]
    exact congrFun this x
  -- There is a state that is not zero, and it shows that `z` is a continuous group of numbers.
  obtain ⟨x₀, e₀, ⟨y₀, -, he₀⟩, l₀⟩ := open' 0
  have x0 : x₀ ≠ 0 := by rintro rfl; rw [inner_zero_left, mul_zero, Complex.zero_re] at he₀; rw [he₀] at l₀; simp at l₀
  have n0 : ⟪x₀, x₀⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr x0
  have ez : ∀ t, z t = ⟪V t x₀, V' t x₀⟫_ℂ / ⟪x₀, x₀⟫_ℂ := fun t => by rw [all, inner_smul_right, (V t).inner_map_map, mul_div_cancel_right₀ _ n0]
  have cz : Continuous z := by
    have : z = fun t => ⟪V t x₀, V' t x₀⟫_ℂ / ⟪x₀, x₀⟫_ℂ := funext ez
    rw [this]
    refine ((cont x₀).inner ?_).div_const _
    exact W.continuous.comp ((cont (W.symm x₀)).comp continuous_neg)
  have z1 : z 0 = 1 := by rw [ez, m.none, m'.none, div_self n0]
  have za : ∀ s t, z (s + t) = z s * z t := fun s t => by
    have a := all (s + t) x₀
    rw [m'.add, all t, map_smul, all s, ← m.add, smul_smul] at a
    have ne : V (s + t) x₀ ≠ 0 := fun h => x0 ((V (s + t)).injective (by rw [h, map_zero]))
    rw [mul_comm]; exact (smul_left_injective ℂ ne a).symm
  obtain ⟨ζ, hζ⟩ := rate cz z1 za
  -- So the energy has a ceiling as well.
  obtain ⟨x, e, ⟨y, hy, he⟩, l⟩ := open' (-(Complex.I * ζ).re - b)
  have back : HasDerivAt (fun t => V t (W.symm x)) (-(ζ • W.symm x + W.symm y)) 0 := by
    have a : HasDerivAt (fun t => z t • V t x) (z 0 • y + ζ • V 0 x) 0 := hζ.smul hy
    have a' := (W.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) a
    rw [show (0 : ℝ) = -0 from neg_zero.symm] at a'
    have a'' := a'.scomp (0 : ℝ) (hasDerivAt_neg 0)
    have f : (fun t => V t (W.symm x)) = ((fun t => W.symm (z t • V t x)) ∘ fun t : ℝ => -t) := funext fun t => by
      simp only [Function.comp_apply]; rw [← all, v', W.symm_apply_apply, neg_neg]
    rw [f]
    refine a''.congr_deriv ?_
    simp [z1, m.none, add_comm]
  have := floor (W.symm x) _ ⟨_, back, rfl⟩
  rw [W.symm.norm_map, inner_neg_right, inner_add_right, inner_smul_right, W.symm.inner_map_map, W.symm.inner_map_map, inner_self_eq_norm_sq_to_K] at this
  have r₁ : ((‖x‖ : ℂ) ^ 2).re = ‖x‖ ^ 2 := by rw [← Complex.ofReal_pow]; exact Complex.ofReal_re _
  have r₂ : ((‖x‖ : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow]; exact Complex.ofReal_im _
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, RCLike.ofReal_eq_complex_ofReal, r₁, r₂] at this he l
  nlinarith

#print axioms rate
#print axioms one_way
end Floor
