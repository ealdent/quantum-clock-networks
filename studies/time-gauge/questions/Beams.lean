import Passing
import Rounded
import Kicks

/- A quantum field with light, on a line. The field has no mass, so its waves move with the speed of light, one part `t + x` to the left and one part `x - t` to the right. A moment is a smooth curve `T` that is less steep than light, and it may bend. On every moment the same questions are asked: how strong the field changes along the moment and across it, with smooth weights on the points `x` of the space. The operators of the questions obey the usual relations of such a field, and nothing else is used about them. The energies at different places do not commute.
  It is shown that such a set of questions fixes the spacetime. If the energies allow to go from the moment `S` to the moment `T`, then `T` is nowhere earlier than `S` (`ahead`). For the other direction it is known that the field can be moved from any moment to a later one with an energy that has a lowest value. With this (`steer`), any spacetime that fits the bare questions is the flat one, with its light (`only`). -/
namespace Beams
open Set Filter Topology MeasureTheory Weights Upward Layers Rounded
open scoped ContDiff

/-- A weight on the left part and a weight on the right part of the field. -/
abbrev Pair := Weight × Weight

section rays
variable (T : Moment) {e : ℝ} (he : |e| ≤ 1)

include he in
/-- How much the reading of a light ray changes at least from place to place. -/
theorem gain : ∃ c, 0 < c ∧ ∀ x y, x ≤ y → c * (y - x) ≤ y + e * T.1.1 y - (x + e * T.1.1 x) := by
  obtain ⟨-, ⟨k, k0, k1, sl⟩, -⟩ := T.1.2
  refine ⟨1 - k, by linarith, fun x y l => ?_⟩
  have h₁ := sl x y
  have h₂ := sl y x
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)] at h₁
  rw [Real.dist_eq, abs_of_nonneg (by linarith)] at h₂
  have h : |e * (T.1.1 y - T.1.1 x)| ≤ k * (y - x) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) he).trans (abs_le.mpr ⟨by linarith, h₂⟩)
  linarith [(abs_le.mp h).1]

include he in
theorem climbs : StrictMono fun x => x + e * T.1.1 x := fun x y l => by
  obtain ⟨c, c0, hc⟩ := gain T he
  have := hc x y l.le
  have : 0 < c * (y - x) := mul_pos c0 (by linarith)
  show x + e * T.1.1 x < y + e * T.1.1 y
  linarith

theorem reaches : Function.Surjective fun x => x + e * T.1.1 x := by
  obtain ⟨-, -, K, cK, hK⟩ := T.1.2
  obtain ⟨ρ, hρ⟩ := cK.isBounded.subset_closedBall 0
  have z : ∀ x, ρ < |x| → x + e * T.1.1 x = x := fun x hx => by
    rw [hK x fun h => ?_, mul_zero, add_zero]
    have := hρ h
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    linarith
  refine (continuous_id.add (continuous_const.mul T.1.cont)).surjective ?_ ?_
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_gt_atTop ρ] with x hx
    exact (z x (hx.trans_le (le_abs_self x))).symm
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_lt_atBot (-ρ)] with x hx
    exact (z x (by linarith [neg_abs_le x])).symm

/-- **Which light ray passes the moment `T` at the place `x`.** For `e = 1` the ray moves to the left, and it is named by `t + x`. For `e = -1` it moves to the right, and it is named by `x - t`. -/
noncomputable def ray : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective _ (climbs T he) (reaches T)

theorem ray_apply (x : ℝ) : ray T he x = x + e * T.1.1 x := rfl

theorem ray_smooth : ContDiff ℝ ∞ (ray T he) := contDiff_id.add (contDiff_const.mul T.2)

theorem ray_back : ContDiff ℝ ∞ (ray T he).symm := by
  have d : ∀ x, HasDerivAt (ray T he) (1 + e * deriv T.1.1 x) x := fun x => (hasDerivAt_id x).add ((((T.2.differentiable (by simp)) x).hasDerivAt).const_mul e)
  refine (ray T he).toHomeomorph.contDiff_symm_deriv (f' := fun x => 1 + e * deriv T.1.1 x) (fun x => ?_) d (ray_smooth T he)
  obtain ⟨c, c0, hc⟩ := gain T he
  have m : Monotone fun x => ray T he x - c * x := fun x y l => by
    show ray T he x - c * x ≤ ray T he y - c * y
    rw [ray_apply, ray_apply]
    linarith [hc x y l]
  have h : deriv (fun x => ray T he x - c * x) x = 1 + e * deriv T.1.1 x - c * 1 := ((d x).sub ((hasDerivAt_id x).const_mul c)).deriv
  have : 0 ≤ deriv (fun x => ray T he x - c * x) x := m.deriv_nonneg
  rw [h] at this
  exact ne_of_gt (by linarith)

end rays

/-- A weight on the places of a moment, as a weight on the rays that pass there. -/
def pull (g : ℝ ≃o ℝ) (h : ContDiff ℝ ∞ g) (h' : ContDiff ℝ ∞ g.symm) : Weight ≃ₗ[ℝ] Weight where
  toFun f := ⟨fun x => f.1 (g x), Passing.carried f.2 h⟩
  invFun f := ⟨fun x => f.1 (g.symm x), Passing.carried f.2 h'⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext (funext fun x => congrArg f.1 (g.apply_symm_apply x))
  right_inv f := Subtype.ext (funext fun x => congrArg f.1 (g.symm_apply_apply x))

theorem one_le : |(1 : ℝ)| ≤ 1 := by rw [abs_one]
theorem neg_le : |(-1 : ℝ)| ≤ 1 := by rw [abs_neg, abs_one]

/-- **The question `q` on the moment `T`.** The two weights in `q` belong to the places. The weights on the rays depend on the moment. -/
noncomputable def ask (T : Moment) : Pair ≃ₗ[ℝ] Pair :=
  (pull (ray T one_le).symm (ray_back T one_le) (ray_smooth T one_le)).prodCongr (pull (ray T neg_le).symm (ray_back T neg_le) (ray_smooth T neg_le))

/-- The overlap of a weight with the slope of another one. -/
noncomputable def overlap (f g : ℝ → ℝ) : ℝ := ∫ x, f x * deriv g x

/-- **How far two questions about the field disturb each other.** This is the usual relation for the slopes and the rates of a field without mass. The left part and the right part count with opposite signs. The number `κ > 0` depends on the unit of the field. -/
noncomputable def disturb (κ : ℝ) : Pair →ₗ[ℝ] Pair →ₗ[ℝ] ℝ := by
  have lin : ∀ (a b : ℝ) (f f' g : Weight), overlap (a • f + b • f').1 g.1 = a * overlap f.1 g.1 + b * overlap f'.1 g.1 := fun a b f f' g => by
    show ∫ x, (a * f.1 x + b * f'.1 x) * deriv g.1 x = _
    unfold overlap
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((integrable f.2.1.continuous (slope g.2)).const_mul a) ((integrable f'.2.1.continuous (slope g.2)).const_mul b)]
    exact integral_congr_ae (Eventually.of_forall fun x => by beta_reduce; ring)
  have lin' : ∀ (a b : ℝ) (f g g' : Weight), overlap f.1 (a • g + b • g').1 = a * overlap f.1 g.1 + b * overlap f.1 g'.1 := fun a b f g g' => by
    show ∫ x, f.1 x * deriv (fun x => a * g.1 x + b * g'.1 x) x = _
    unfold overlap
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((integrable f.2.1.continuous (slope g.2)).const_mul a) ((integrable f.2.1.continuous (slope g'.2)).const_mul b)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have : deriv (fun x => a * g.1 x + b * g'.1 x) x = a * deriv g.1 x + b * deriv g'.1 x := ((((g.2.1.differentiable (by simp)) x).hasDerivAt.const_mul a).add (((g'.2.1.differentiable (by simp)) x).hasDerivAt.const_mul b)).deriv
    beta_reduce
    rw [this]; ring
  exact LinearMap.mk₂ ℝ (fun h k => κ * (overlap h.2.1 k.2.1 - overlap h.1.1 k.1.1))
    (fun h h' k => by
      have h₁ := lin 1 1 h.1 h'.1 k.1
      have h₂ := lin 1 1 h.2 h'.2 k.2
      rw [one_smul, one_smul, one_mul, one_mul] at h₁ h₂
      show κ * (overlap (h.2 + h'.2).1 k.2.1 - overlap (h.1 + h'.1).1 k.1.1) = _
      rw [h₁, h₂]; ring)
    (fun c h k => by
      have h₁ := lin c 0 h.1 0 k.1
      have h₂ := lin c 0 h.2 0 k.2
      rw [zero_smul, add_zero, zero_mul, add_zero] at h₁ h₂
      show κ * (overlap (c • h.2).1 k.2.1 - overlap (c • h.1).1 k.1.1) = c * _
      rw [h₁, h₂]; ring)
    (fun h k k' => by
      have h₁ := lin' 1 1 h.1 k.1 k'.1
      have h₂ := lin' 1 1 h.2 k.2 k'.2
      rw [one_smul, one_smul, one_mul, one_mul] at h₁ h₂
      show κ * (overlap h.2.1 (k.2 + k'.2).1 - overlap h.1.1 (k.1 + k'.1).1) = _
      rw [h₁, h₂]; ring)
    (fun c h k => by
      have h₁ := lin' c 0 h.1 k.1 0
      have h₂ := lin' c 0 h.2 k.2 0
      rw [zero_smul, add_zero, zero_mul, add_zero] at h₁ h₂
      show κ * (overlap h.2.1 (c • k.2).1 - overlap h.1.1 (c • k.1).1) = c * _
      rw [h₁, h₂]; ring)

theorem disturb_apply (κ : ℝ) (h k : Pair) : disturb κ h k = κ * (overlap h.2.1 k.2.1 - overlap h.1.1 k.1.1) := rfl

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {κ : ℝ} {W : Pair → J ≃ₗᵢ[ℂ] J}

/-- The questions about the field on the moment `T`, as operators. -/
noncomputable def field (W : Pair → J ≃ₗᵢ[ℂ] J) (T : Moment) (q : Pair) : J →L[ℂ] J := (W (ask T q)).toContinuousLinearEquiv.toContinuousLinearMap

/-- **For a field with light the energies say what is later.** If the questions on the moment `S` can be moved to the questions on `T` with an energy that has a lowest value all the way, then `T` is at no place earlier than `S`. The way may lead over any moments. -/
theorem ahead [Nontrivial J] (w : Kicks.Weyl W (disturb κ)) (κ0 : 0 < κ) {S T : Moment} (h : Later (field W) S T) (x : ℝ) : S.1.1 x ≤ T.1.1 x := by
  obtain ⟨c, ca, cb, rate⟩ := Kicks.forward w h
  have p : ∀ s, Passing.Passes (fun t => (ray (c t) one_le).symm) s := fun s => by
    refine ⟨ray_back (c s) one_le, ray_smooth (c s) one_le, fun f hf k hk => ?_⟩
    obtain ⟨d, hd, pos⟩ := rate s (⟨f, hf⟩, 0) ((ask (c s)).symm (⟨k, hk⟩, 0))
    have e : ∀ t, disturb κ (ask (c t) (⟨f, hf⟩, 0)) (ask (c s) ((ask (c s)).symm (⟨k, hk⟩, 0))) = -κ * ∫ x, f ((ray (c t) one_le).symm x) * deriv k x := fun t => by
      rw [LinearEquiv.apply_symm_apply, disturb_apply]
      have z : overlap (ask (c t) (⟨f, hf⟩, 0)).2.1 (0 : Weight).1 = 0 := by
        have : deriv (0 : Weight).1 = fun _ => 0 := funext fun x => deriv_const x (0 : ℝ)
        unfold overlap
        simp only [this, mul_zero, integral_zero]
      show κ * (overlap (ask (c t) (⟨f, hf⟩, 0)).2.1 (0 : Weight).1 - ∫ x, f ((ray (c t) one_le).symm x) * deriv k x) = _
      rw [z]; ring
    have hd' := hd.const_mul (-κ)⁻¹
    have same : (fun t => (-κ)⁻¹ * disturb κ (ask (c t) (⟨f, hf⟩, 0)) (ask (c s) ((ask (c s)).symm (⟨k, hk⟩, 0)))) = fun t => ∫ x, f ((ray (c t) one_le).symm x) * deriv k x := funext fun t => by
      rw [e, inv_mul_cancel_left₀ (neg_ne_zero.mpr κ0.ne')]
    rw [same] at hd'
    refine ⟨_, hd', fun k' => ?_⟩
    have : (⟨f, hf⟩, 0) = (ask (c s)).symm (⟨k, hk⟩, 0) := by
      rw [LinearEquiv.eq_symm_apply]
      exact Prod.ext (Subtype.ext (funext fun x => (k' x).symm)) (Subtype.ext rfl)
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (by linarith)) (pos this)
  have := Passing.forward p zero_le_one (ray T one_le x)
  simp only [ca, cb, OrderIso.symm_apply_apply] at this
  have := (ray S one_le).monotone this
  rw [OrderIso.apply_symm_apply, ray_apply, ray_apply] at this
  linarith

/-- The flat spacetime with its smooth moments is an account of the bare questions about the field. The property `steer` is known: from every moment to a later one the field can be moved, with an energy that has a lowest value. -/
theorem account [Nontrivial J] (w : Kicks.Weyl W (disturb κ)) (κ0 : 0 < κ) (steer : ∀ S T : Moment, (∀ x, S.1.1 x ≤ T.1.1 x) → Later (field W) S T) :
    Account (field W) fun T : Moment => Even.upto T.1 :=
  ⟨Even.moments isOpen_univ ordConnected_univ (mem_univ 0) fine, fun S T => ⟨fun h => Even.nowhere.mpr (ahead w κ0 h), fun h => steer S T (Even.nowhere.mp h)⟩⟩

/-- **The bare questions about a quantum field with light have the flat spacetime as their only account.** Take away from every question the time and the place where it is asked. Let some spacetime `M` have moments such that one occasion is later than another one, by the energies alone, if and only if its moment in `M` is nowhere earlier. Then `M` is the flat spacetime: there is a one-to-one map that keeps nearness, that keeps which event can influence which, and that takes the moment `T` to the moment of the same occasion in `M`. -/
theorem only [Nontrivial J] (w : Kicks.Weyl W (disturb κ)) (κ0 : 0 < κ) (steer : ∀ S T : Moment, (∀ x, S.1.1 x ≤ T.1.1 x) → Later (field W) S T)
    {M : Type*} [TopologicalSpace M] [PartialOrder M] [T2Space M] {P : Moment → Set M} (a : Account (field W) P) (n : Nudges P) :
    ∃ θ : Even.Event univ ℝ ≃ₜ M, (∀ p q, p ≤ q ↔ θ p ≤ θ q) ∧ ∀ T p, p ∈ Even.upto T.1 ↔ θ p ∈ P T :=
  emerges (account w κ0 steer) a (Even.nudges ordConnected_univ fine) n

#print axioms ray_back
#print axioms ahead
#print axioms account
#print axioms only
end Beams
