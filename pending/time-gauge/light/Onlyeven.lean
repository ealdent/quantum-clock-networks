import Restless
import Evenmix

/- **Matter that nothing leaves alone moves, or all its levels have the same chance.** The matter has finitely many levels. By `Restless`, matter that stands still in the histories is matter to which neither its energy nor the light does anything. By `Evenmix`, only one kind of state is left then: all levels have the same chance. This is complete equilibrium, or equilibrium at an infinite temperature. The main theorem is `only_even`. `box_even` is the case of light and matter in a box, and `universe_even` is the case of a closed universe with a size. -/
namespace Onlyeven
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Inlight (Evolves drive)
open Stored (same)
open Waveclocks (Field law beside beside_at)
open Atomlight (beside_add beside_smul beside_norm beside_star)
open Truelight (glow)
open Populated (Moving beside_mul)
open Standstill Restless
open Evenmix (Whole tr nearly_even)

section inside
variable {Q W : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **The matter as a part of something larger.** `E` turns each quantity of the matter into a quantity of the larger thing, and keeps sums, products and reverses. The larger thing can be the matter itself, or the matter together with the size of the universe. -/
structure Inside (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) : Prop where
  add : ∀ A B, E (A + B) = E A + E B
  smul : ∀ (c : ℂ) A, E (c • A) = c • E A
  mul : ∀ A B, E (A * B) = E A * E B
  star : ∀ A, E (adjoint A) = adjoint (E A)
  one : E 1 = 1
  small : ∀ A, ‖E A‖ ≤ ‖A‖

theorem inside_self : Inside fun A : Q →L[ℂ] Q => A := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, fun _ => le_rfl⟩

theorem inside_beside {κ : Type*} [Countable κ] : Inside fun A : Q →L[ℂ] Q => beside (κ := κ) A := ⟨beside_add, beside_smul, beside_mul, fun A => (beside_star A).symm, Uneventful.beside_one, beside_norm⟩

variable {E : (Q →L[ℂ] Q) → (W →L[ℂ] W)}

theorem Inside.acts (hE : Inside E) (A B : Q →L[ℂ] Q) : Standstill.acts (E A) (E B) = E (Standstill.acts A B) := by
  have e : E (Standstill.acts A B) + E (B * A) = E (A * B) := by rw [← hE.add, Standstill.acts, sub_add_cancel]
  rw [eq_sub_of_add_eq e, Standstill.acts, hE.mul, hE.mul]

/-- One after the other. -/
theorem Inside.next {κ : Type*} [Countable κ] (hE : Inside E) : Inside fun A => beside (κ := κ) (E A) where
  add A B := by rw [hE.add, beside_add]
  smul c A := by rw [hE.smul, beside_smul]
  mul A B := by rw [hE.mul, beside_mul]
  star A := by rw [hE.star, beside_star]
  one := by rw [hE.one]; exact Uneventful.beside_one
  small A := (beside_norm _).trans (hE.small A)

/-- What the matter shows in the state `v`. -/
noncomputable def view (hE : Inside E) (v : W) : (Q →L[ℂ] Q) →ₗ[ℂ] ℂ where
  toFun A := ⟪v, E A v⟫_ℂ
  map_add' A B := by rw [hE.add, ContinuousLinearMap.add_apply, inner_add_right]
  map_smul' c A := by rw [hE.smul, ContinuousLinearMap.smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul]

theorem view_at (hE : Inside E) (v : W) (A : Q →L[ℂ] Q) : view hE v A = ⟪v, E A v⟫_ℂ := rfl

theorem view_one (hE : Inside E) (v : W) : view hE v 1 = (‖v‖ : ℂ) ^ 2 := by
  rw [view_at, hE.one, ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K]
  rfl

theorem view_star (hE : Inside E) (v : W) (A : Q →L[ℂ] Q) : ‖view hE v (adjoint A)‖ = ‖view hE v A‖ := by
  rw [view_at, view_at, hE.star, adjoint_inner_right, ← inner_conj_symm, RCLike.norm_conj]

theorem acts_star (A B : Q →L[ℂ] Q) : acts (adjoint A) B = -adjoint (acts A (adjoint B)) := by
  have e : ∀ X Y : Q →L[ℂ] Q, adjoint (X * Y) = adjoint Y * adjoint X := fun X Y => adjoint_comp X Y
  rw [acts, acts, map_sub, e, e, adjoint_adjoint, neg_sub]

theorem view_back (hE : Inside E) (v : W) (A B : Q →L[ℂ] Q) : ‖view hE v (acts (adjoint A) B)‖ = ‖view hE v (acts A (adjoint B))‖ := by
  rw [acts_star, map_neg, norm_neg, view_star]

end inside

section collect
variable {Q W : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [FiniteDimensional ℂ Q] [Nontrivial Q] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **Many states at once.** If the operators `A i` hardly do anything to the matter in any of the states `v j`, counted with the weights `r j`, then in all of them together the levels of the matter have nearly the same chance. -/
theorem collect {ι : Type*} [Fintype ι] {A : ι → Q →L[ℂ] Q} (whole : Whole A) : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ {J : Type} [Fintype J] {E : (Q →L[ℂ] Q) → (W →L[ℂ] W)} (hE : Inside E) (v : J → W) (r : J → ℝ) (z : ℝ), (∀ j, 0 ≤ r j) → 0 ≤ z →
    (∀ i B, ∑ j, r j * ‖view hE (v j) (acts (A i) B)‖ ≤ z * ‖B‖) → ∀ X, ∑ j, r j * ‖⟪v j, E X (v j)⟫_ℂ - (‖v j‖ : ℂ) ^ 2 * (tr X / Module.finrank ℂ Q)‖ ≤ κ * z * ‖X‖ := by
  obtain ⟨κ, κ0, all⟩ := nearly_even whole
  refine ⟨κ, κ0, fun {J} _ {E} hE v r z r0 z0 h X => ?_⟩
  choose u u1 hu using fun j => phase (⟪v j, E X (v j)⟫_ℂ - (‖v j‖ : ℂ) ^ 2 * (tr X / Module.finrank ℂ Q))
  let ω : (Q →L[ℂ] Q) →ₗ[ℂ] ℂ := ∑ j, ((r j : ℂ) * u j) • view hE (v j)
  have at_ : ∀ Y, ω Y = ∑ j, ((r j : ℂ) * u j) * view hE (v j) Y := fun Y => by
    show (∑ j, ((r j : ℂ) * u j) • view hE (v j)) Y = _
    rw [LinearMap.sum_apply]
    rfl
  have small : ∀ Y, ‖ω Y‖ ≤ ∑ j, r j * ‖view hE (v j) Y‖ := fun Y => by
    rw [at_]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [norm_mul, norm_mul, u1, mul_one, Complex.norm_real, Real.norm_of_nonneg (r0 j)]
  have k := all ω z z0 (fun i B => (small _).trans (h i B)) (fun i B => (small _).trans ?_) X
  · refine le_trans (le_of_eq ?_) k
    have e : ω X - ω 1 * tr X / Module.finrank ℂ Q = ((∑ j, r j * ‖⟪v j, E X (v j)⟫_ℂ - (‖v j‖ : ℂ) ^ 2 * (tr X / Module.finrank ℂ Q)‖ : ℝ) : ℂ) := by
      rw [at_, at_, mul_div_assoc, Finset.sum_mul, ← Finset.sum_sub_distrib, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.ofReal_mul, ← hu j, view_one, view_at]
      ring
    rw [e, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (r0 j) (norm_nonneg _))]
  · have b := h i (adjoint B)
    rw [LinearIsometryEquiv.norm_map] at b
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) b
    exact congrArg _ (view_back hE (v j) (A i) B)

end collect

section rate
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [FiniteDimensional ℂ Q]

omit [CompleteSpace Q] in
/-- With finitely many levels it is enough to know the rate for each state. -/
theorem each_state {A : ℝ → Q →L[ℂ] Q} {A' : Q →L[ℂ] Q} {t : ℝ} (h : ∀ w, HasDerivAt (fun t => A t w) (A' w) t) : HasDerivAt A A' t := by
  have e : ∀ X : Q →L[ℂ] Q, X = ∑ j, Friedmann.step (stdOrthonormalBasis ℂ Q j) (X (stdOrthonormalBasis ℂ Q j)) := Evenmix.all_steps
  rw [e A', show A = fun t => ∑ j, Friedmann.step (stdOrthonormalBasis ℂ Q j) (A t (stdOrthonormalBasis ℂ Q j)) from funext fun t => e (A t)]
  exact HasDerivAt.fun_sum fun j _ => ((ContinuousLinearMap.smulRightL ℂ Q Q (innerSL ℂ (stdOrthonormalBasis ℂ Q j))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (h _)

/-- **The energy gives the rates.** If `h` is the energy behind the law `R` of the matter, then every quantity `B` has the rate `i (h B - B h)`. -/
theorem rate_of {R : ℝ → Q ≃ₗᵢ[ℂ] Q} {h : Q →L[ℂ] Q} (self : adjoint h = h) (moves : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (B : Q →L[ℂ] Q) : Rate R B (Complex.I • acts h B) := fun t => by
  let A : ℝ → Q →L[ℂ] Q := fun t => ((R t).symm.toContinuousLinearEquiv : Q →L[ℂ] Q)
  have dA : HasDerivAt A (Complex.I • (A t * h)) t := each_state fun w => moves w t
  have back : ∀ t, star (A t) = ((R t).toContinuousLinearEquiv : Q →L[ℂ] Q) := fun t => ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => by
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_inner_left]
    show ⟪x, (R t).symm y⟫_ℂ = ⟪R t x, y⟫_ℂ
    rw [← LinearIsometryEquiv.inner_map_map (R t) x, LinearIsometryEquiv.apply_symm_apply]
  have e : carried R B = fun t => A t * B * star (A t) := funext fun t => by rw [back]; rfl
  have dS : HasDerivAt (fun t => star (A t)) (star (Complex.I • (A t * h))) t := (starL' ℝ (A := Q →L[ℂ] Q)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t dA
  have k := (dA.mul_const B).mul dS
  rw [e]
  refine k.congr_deriv ?_
  have s : star (Complex.I • (A t * h)) = -(Complex.I • (h * star (A t))) := by
    rw [star_smul, star_mul, ContinuousLinearMap.star_eq_adjoint h, self, show star Complex.I = -Complex.I from Complex.conj_I, neg_smul]
  show _ = A t * (Complex.I • acts h B) * _
  rw [s, ← back, acts]
  simp only [smul_sub, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_neg, mul_assoc]
  abel

end rate

section calm
variable {κ : Type*} [Countable κ] {Q W : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {E : (Q →L[ℂ] Q) → (W →L[ℂ] W)} {J : Type} [Fintype J] {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {χ : J → Field κ W} {T y : ℝ}

/-- **Hardly anything about the matter changes** in the histories `χ j` during the time `T`. For every quantity `B` of the matter with a size of at most one, the changes of its mean from the time zero to the time `t`, added up over the histories, are at most `y`. -/
def Calm (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (χ : J → Field κ W) (T y : ℝ) : Prop := ∀ B : Q →L[ℂ] Q, ‖B‖ ≤ 1 → ∀ t, 0 ≤ t → t ≤ T → stir (fun _ => U) χ (beside (E B)) t ≤ y

omit [Countable κ] [CompleteSpace W] in
theorem stir_pos (X : Field κ W →L[ℂ] Field κ W) (t : ℝ) : 0 ≤ stir (fun _ => U) χ X t := Finset.sum_nonneg fun _ _ => norm_nonneg _

omit [Countable κ] [CompleteSpace Q] [CompleteSpace W] in
theorem calm_pos (h : Calm U E χ T y) (T0 : 0 ≤ T) : 0 ≤ y := (stir_pos _ 0).trans (h 0 (by rw [norm_zero]; exact zero_le_one) 0 le_rfl T0)

theorem stir_num (hE : Inside E) (c : ℂ) (B : Q →L[ℂ] Q) (t : ℝ) : stir (fun _ => U) χ (beside (E (c • B))) t = ‖c‖ * stir (fun _ => U) χ (beside (E B)) t := by
  rw [stir, stir, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(hE.next (κ := κ)).smul, mean_smul, mean_smul, ← mul_sub, norm_mul]

omit [CompleteSpace Q] in
/-- Every operator is a number times one with a size of at most one. -/
theorem sized (B : Q →L[ℂ] Q) : ∃ B' : Q →L[ℂ] Q, ‖B'‖ ≤ 1 ∧ B = (‖B‖ : ℂ) • B' := by
  by_cases b : ‖B‖ = 0
  · exact ⟨0, by rw [norm_zero]; exact zero_le_one, by rw [smul_zero, norm_eq_zero.mp b]⟩
  · refine ⟨(‖B‖ : ℂ)⁻¹ • B, ?_, by rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast b), one_smul]⟩
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ b]

theorem calm_all (hE : Inside E) (h : Calm U E χ T y) (B : Q →L[ℂ] Q) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) : stir (fun _ => U) χ (beside (E B)) t ≤ y * ‖B‖ := by
  obtain ⟨B', b1, e⟩ := sized B
  rw [e, stir_num hE, ← e, Complex.norm_real, norm_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right (h B' b1 t t0 tT) (norm_nonneg _)

/-- Then hardly anything happens to a quantity and its rates. -/
theorem calm_stirred (hE : Inside E) (h : Calm U E χ T y) (a : κ → Q →L[ℂ] Q) (s : Finset κ) (B C : Q →L[ℂ] Q) {c t : ℝ} (c0 : 0 ≤ c) (t0 : 0 ≤ t) (tT : t ≤ T) : stirred U (fun k => E (a k)) s χ (E B) (E C) c t ≤ y * (c * ‖B‖ + load a s B C) := by
  have hn := hE.next (κ := κ)
  have y0 := calm_pos h (t0.trans tT)
  have each : ∀ k ∈ s, stir (fun _ => U) χ (acts (beside (E (a k))) (beside (E B))) t + stir (fun _ => U) χ (acts (adjoint (beside (E (a k)))) (beside (E B))) t ≤ y * (4 * (‖a k‖ * ‖B‖)) := fun k _ => by
    rw [← hn.star, hn.acts, hn.acts]
    have h1 := (calm_all hE h (acts (a k) B) t0 tT).trans (mul_le_mul_of_nonneg_left (acts_norm (a k) B) y0)
    have h2 := (calm_all hE h (acts (adjoint (a k)) B) t0 tT).trans (mul_le_mul_of_nonneg_left (acts_norm (adjoint (a k)) B) y0)
    rw [LinearIsometryEquiv.norm_map] at h2
    linarith
  have sum := Finset.sum_le_sum each
  rw [← Finset.mul_sum] at sum
  have b := mul_le_mul_of_nonneg_left (calm_all hE h B t0 tT) c0
  have d := calm_all hE h C t0 tT
  rw [stirred, bustle, load]
  linarith

end calm

section main
variable {κ : Type*} [Countable κ] [DecidableEq κ] {f : κ → ℝ} {s : Finset κ} {γ : ℝ} {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [FiniteDimensional ℂ Q] [Nontrivial Q] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {E : (Q →L[ℂ] Q) → (W →L[ℂ] W)} {J : Type} [Fintype J] {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {χ : J → Field κ W}

/-- What the energy `h` of the matter and its interactions `a k` with the waves of `s` do to the matter. -/
def deeds (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) (s : Finset κ) : Option {k // k ∈ s} → Q →L[ℂ] Q
  | none => h
  | some k => a k.1

/-- **All levels of the matter have nearly the same chance** in the histories `χ j`, at the time `t`: up to the error `z`, the mean of every quantity `X` is its even mean, which is the sum over all levels divided by their number. `r j` is the weight with which the history counts, and `‖χ j‖ ^ 2` is its chance. -/
def Even (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (χ : J → Field κ W) (r : J → ℝ) (z t : ℝ) : Prop :=
  ∀ X : Q →L[ℂ] Q, ∑ j, r j * ‖mean U (χ j) (beside (E X)) t - (‖χ j‖ : ℂ) ^ 2 * (tr X / Module.finrank ℂ Q)‖ ≤ z * ‖X‖

omit [DecidableEq κ] [FiniteDimensional ℂ Q] [Nontrivial Q] in
/-- It is enough to look at quantities with a size of at most one. -/
theorem for_all (hE : Inside E) {r : J → ℝ} {A : Q →L[ℂ] Q} {z : ℝ} (h : ∀ B, ‖B‖ ≤ 1 → ∑ j, r j * ‖view hE.next (U 0 (χ j)) (acts A B)‖ ≤ z) (B : Q →L[ℂ] Q) : ∑ j, r j * ‖view hE.next (U 0 (χ j)) (acts A B)‖ ≤ z * ‖B‖ := by
  obtain ⟨B', b1, e⟩ := sized B
  have k : acts A B = (‖B‖ : ℂ) • acts A B' := by
    conv_lhs => rw [e]
    rw [acts, acts, smul_sub, mul_smul_comm, smul_mul_assoc]
  rw [k]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (h B' b1) (norm_nonneg B))
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, norm_smul, Complex.norm_real, norm_norm]
  ring

omit [DecidableEq κ] [FiniteDimensional ℂ Q] [Nontrivial Q] in
/-- What holds at the time zero holds up to the change at all times. -/
theorem even_later (hE : Inside E) {T y : ℝ} (calm : Calm U E χ T y) {r : J → ℝ} (r0 : ∀ j, 0 ≤ r j) (r1 : ∀ j, r j ≤ 1) {z : ℝ} (h : Even U E χ r z 0) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) : Even U E χ r (z + y) t := fun X => by
  have a := calm_all hE calm X t0 tT
  refine le_trans ?_ ((add_le_add (h X) a).trans_eq (by ring))
  rw [stir, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have m := mul_le_mul_of_nonneg_right (r1 j) (norm_nonneg (mean U (χ j) (beside (E X)) t - mean U (χ j) (beside (E X)) 0))
  have n := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (mean U (χ j) (beside (E X)) t) (mean U (χ j) (beside (E X)) 0) ((‖χ j‖ : ℂ) ^ 2 * (tr X / Module.finrank ℂ Q))) (r0 j)
  linarith

/-- **The matter moves, or all its levels have the same chance.** The state `Φ` is a mixture of histories `χ j` up to the time `T`, in which the waves go on and the matter obeys Schrödinger's equation (`Moving`, up to the error `δ`). If in these histories hardly anything about the matter changes (`Calm` with a small `y`), then all its levels have nearly the same chance during this whole time (`Even`, up to `K (y + δ)`). A history counts with a weight `r j`, which is at most the strength in it of each wave that acts on the matter. -/
def Movesoreven (f : κ → ℝ) (s : Finset κ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (a : κ → Q →L[ℂ] Q) (N : κ → ℕ) (Φ : Field κ W) (T δ K : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ), Moving f R U (fun k => E (a k)) N s Φ T δ χ w ρ ∧
    ∀ y, Calm U E χ T y → ∀ r : J → ℝ, (∀ j, 0 ≤ r j) → (∀ j, r j ≤ 1) → (∀ j, ∀ k ∈ s, a k ≠ 0 → r j ≤ ρ j k) → ∀ t, 0 ≤ t → t ≤ T → Even U E χ r (K * (y + δ)) t

/-- **Matter that nothing leaves alone stands still only if all its levels have the same chance.** The matter has finitely many levels, the energy `h`, and the interactions `a k` with the waves of `s`, which have different frequencies. No part of it is left alone: only numbers commute with `h`, with all `a k` and with their reverses (`Whole`). Then there is a number `K` with the following property. For every error `δ` there are a time `T` and a number `N₀` of quanta. *Every* state `Φ` that never changes is of the kind `Movesoreven`, if the waves are measured in units of at least `N₀` quanta.

The matter can be a part of something larger, for example of a universe with a size. `E` puts the quantities of the matter into it, and `R` is the law of the larger thing without the light. -/
theorem only_even (ap : Apart f s γ) (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) (whole : Whole (deeds h a s)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, 0 < T ∧ ∃ N₀ : ℕ, ∀ (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (N : κ → ℕ) (Φ : Field κ W),
    Inside E → (∀ v, Continuous fun t => R t v) → (∀ B, Rate R (E B) (E (Complex.I • acts h B))) → (Evolves (law f R) U fun _ => glow (fun k => E (a k)) N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) → Movesoreven f s R U E a N Φ T δ K := by
  obtain ⟨κ₀, κ0, all⟩ := collect (W := Field κ W) whole
  set G := ∑ k ∈ s, ‖a k‖ with hG
  set F := ∑ k ∈ s, f k with hF
  have G0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have fpos : ∀ k ∈ s, 0 ≤ f k := fun k hk => (ap.pos.trans_le (ap.high k hk)).le
  have F0 : 0 ≤ F := Finset.sum_nonneg fpos
  set c := 2 * ‖h‖ with hc
  have c0 : 0 ≤ c := by positivity
  set L := F + (c + 4 * (G * 1)) with hL
  have L0 : 0 ≤ L := by positivity
  refine ⟨κ₀ * (L + 1) + 1, by positivity, fun δ δ0 => ?_⟩
  obtain ⟨T, T0, N₀, main⟩ := restless (W := W) ap G0 zero_le_one c0 δ0
  refine ⟨T, T0, N₀, fun E R U N Φ hE cont rate hU one rest big => ?_⟩
  obtain ⟨J, i, χ, w, ρ, mov, told⟩ := main R U (fun k => E (a k)) N Φ cont hU one rest big (Finset.sum_le_sum fun k _ => hE.small (a k))
  refine ⟨J, i, χ, w, ρ, mov, fun y calm r r0 r1 rρ t t0 tT => ?_⟩
  have y0 := calm_pos calm T0.le
  have sizeC : ∀ B : Q →L[ℂ] Q, ‖B‖ ≤ 1 → ‖Complex.I • acts h B‖ ≤ c := fun B b1 => by
    rw [norm_smul, Complex.norm_I, one_mul]
    refine (acts_norm h B).trans ?_
    have := mul_le_mul_of_nonneg_left b1 (norm_nonneg h)
    linarith
  have few : ∀ (B : Q →L[ℂ] Q), ‖B‖ ≤ 1 → ∀ v, 0 ≤ v → v ≤ F → ∀ t, 0 ≤ t → t ≤ T → stirred U (fun k => E (a k)) s χ (E B) (E (Complex.I • acts h B)) v t ≤ y * L := fun B b1 v v0 vF t t0 tT => by
    refine (calm_stirred hE calm a s B (Complex.I • acts h B) v0 t0 tT).trans (mul_le_mul_of_nonneg_left ?_ y0)
    exact add_le_add ((mul_le_mul vF b1 (norm_nonneg _) F0).trans_eq (mul_one F)) (load_le G0 le_rfl b1 (sizeC B b1))
  have each : ∀ o B, ∑ j, r j * ‖view hE.next (U 0 (χ j)) (acts (deeds h a s o) B)‖ ≤ (y * L + δ) * ‖B‖ := fun o => for_all hE fun B b1 => by
    have small := told (E B) (E (Complex.I • acts h B)) (rate B) ((hE.small B).trans b1) ((hE.small _).trans (sizeC B b1))
    rcases o with _ | ⟨k, hk⟩
    · obtain ⟨t, t0, tT, le⟩ := small.2
      have u := few B b1 0 le_rfl F0 t t0 tT
      refine (Finset.sum_le_sum fun j _ => (mul_le_of_le_one_left (norm_nonneg _) (r1 j)).trans_eq ?_).trans (by linarith)
      show ‖view hE.next (U 0 (χ j)) (acts h B)‖ = ‖mean U (χ j) (beside (E (Complex.I • acts h B))) 0‖
      rw [(hE.next (κ := κ)).smul, mean_smul, norm_mul, Complex.norm_I, one_mul]
      rfl
    · by_cases ak : a k = 0
      · refine (Finset.sum_eq_zero fun j _ => ?_).trans_le (by positivity)
        rw [show acts (deeds h a s (some ⟨k, hk⟩)) B = 0 by show acts (a k) B = 0; rw [ak, acts, zero_mul, mul_zero, sub_zero], map_zero, norm_zero, mul_zero]
      obtain ⟨t, t0, tT, le⟩ := small.1 k hk
      have u := few B b1 (f k) (fpos k hk) (Finset.single_le_sum fpos hk) t t0 tT
      refine (Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_right (rρ j k hk ak) (norm_nonneg _)).trans_eq ?_).trans (by linarith)
      rw [hE.acts]
      rfl
  have z0 : 0 ≤ y * L + δ := by positivity
  have now : Even U E χ r (κ₀ * (y * L + δ)) 0 := fun X => by
    have k := all hE.next (fun j => U 0 (χ j)) r _ r0 z0 each X
    simp only [LinearIsometryEquiv.norm_map] at k
    exact k
  intro X
  refine (even_later hE calm r0 r1 now t0 tT X).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  nlinarith [mul_nonneg κ0 y0, mul_nonneg κ0 δ0.le, mul_nonneg (mul_nonneg κ0 δ0.le) L0]

/-- `h` is the energy behind the law `P` of the matter. -/
structure Behind (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (h : Q →L[ℂ] Q) : Prop where
  cont : ∀ v, Continuous fun t => P t v
  self : adjoint h = h
  moves : ∀ w t, HasDerivAt (fun t => (P t).symm w) (Complex.I • (P t).symm (h w)) t

omit [Nontrivial Q] in
/-- Every law that is continuous in time and does the same at every time has an energy. -/
theorem behind_there {P : ℝ → Q ≃ₗᵢ[ℂ] Q} (cont : ∀ w, Continuous fun t => P t w) (group : ∀ s t w, P (s + t) w = P s (P t w)) : ∃ h, Behind P h := by
  obtain ⟨h, sym, moves⟩ := Boxlaw.matter cont group
  exact ⟨h, cont, ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => by rw [adjoint_inner_left, sym], moves⟩

/-- **Light and matter in a box.** Every state of the light and the matter that never changes is of the kind `Movesoreven`. -/
theorem box_even (ap : Apart f s γ) (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) (whole : Whole (deeds h a s)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, 0 < T ∧ ∃ N₀ : ℕ, ∀ (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (U : ℝ → Field κ Q ≃ₗᵢ[ℂ] Field κ Q) (N : κ → ℕ) (Φ : Field κ Q),
    Behind P h → (Evolves (law f P) U fun _ => glow a N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) → Movesoreven f s P U (fun B => B) a N Φ T δ K := by
  obtain ⟨K, K0, all⟩ := only_even (W := Q) ap h a whole
  refine ⟨K, K0, fun δ δ0 => ?_⟩
  obtain ⟨T, T0, N₀, all⟩ := all δ δ0
  exact ⟨T, T0, N₀, fun P U N Φ e hU one rest big => all (fun B => B) P U N Φ inside_self e.cont (rate_of e.self e.moves) hU one rest big⟩

/-- **A closed universe.** Its size, the light and the matter are in *any* state that never changes. Then this state is of the kind `Movesoreven`. `sizes P` is the law of the size and the matter without the light. The energy of the size counts with the opposite sign, as in general relativity. -/
theorem universe_even (ap : Apart f s γ) (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) (whole : Whole (deeds h a s)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, 0 < T ∧ ∃ N₀ : ℕ, ∀ (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)) (N : κ → ℕ) (Φ : Field κ (Field Unit Q)),
    Behind P h → (Evolves (law f (Populated.sizes P)) U fun _ => glow (Populated.does a) N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) → Movesoreven f s (Populated.sizes P) U (fun B => beside B) a N Φ T δ K := by
  obtain ⟨K, K0, all⟩ := only_even (W := Field Unit Q) ap h a whole
  refine ⟨K, K0, fun δ δ0 => ?_⟩
  obtain ⟨T, T0, N₀, all⟩ := all δ δ0
  exact ⟨T, T0, N₀, fun P U N Φ e hU one rest big => all (fun B => beside B) (Populated.sizes P) U N Φ inside_beside (Lawstands.field_cont e.cont) (fun B => rate_beside (rate_of e.self e.moves B)) hU one rest big⟩

end main

#print axioms inside_self
#print axioms inside_beside
#print axioms Inside.acts
#print axioms Inside.next
#print axioms view_at
#print axioms view_one
#print axioms view_star
#print axioms acts_star
#print axioms view_back
#print axioms collect
#print axioms each_state
#print axioms rate_of
#print axioms stir_pos
#print axioms calm_pos
#print axioms stir_num
#print axioms sized
#print axioms calm_all
#print axioms calm_stirred
#print axioms for_all
#print axioms even_later
#print axioms only_even
#print axioms behind_there
#print axioms box_even
#print axioms universe_even
end Onlyeven
