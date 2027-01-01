import Alwaysmoves

/- **Matter in strong light has no state of its own, as long as the whole never changes.** This is about the unchanging state itself, and no division into histories is needed to say it. For every state `q` of the matter, the chance that the matter is found *not* in `q` is at least a fixed amount that grows with the strength of the light (`no_state`). So matter and light belong together. The proof goes through the histories: if the matter had a state of its own in the whole, it would have the same state in each history at every time, and nothing about it would change. But something does change (`Alwaysmoves`). -/
namespace Notalone
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Waveclocks (Field beside)
open Truecounts (dim)
open Friedmann (step step_at)
open Standstill Restless Onlyeven Ownstate Alwaysmoves

section one
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {F : (Q →L[ℂ] Q) → (V →L[ℂ] V)}

/-- The part of the state `x` in which the matter is not in the state `q`. -/
noncomputable def other (F : (Q →L[ℂ] Q) → (V →L[ℂ] V)) (q : Q) (x : V) : V := x - F (step q q) x

omit [CompleteSpace Q] in
theorem step_twice {q : Q} (one : ‖q‖ = 1) : step q q * step q q = step q q := ContinuousLinearMap.ext fun v => by
  rw [ContinuousLinearMap.mul_apply, step_at, step_at, inner_smul_right, inner_self_eq_norm_sq_to_K, one]
  norm_num

/-- The two parts of a state, with the matter in `q` and not in `q`, are at right angles. -/
theorem split (hF : Inside F) {q : Q} (one : ‖q‖ = 1) (x : V) : ⟪F (step q q) x, other F q x⟫_ℂ = 0 := by
  have st : adjoint (F (step q q)) = F (step q q) := by rw [← hF.star, step_self]
  have tw : F (step q q) (F (step q q) x) = F (step q q) x := by rw [← ContinuousLinearMap.mul_apply, ← hF.mul, step_twice one]
  rw [← st, adjoint_inner_left, other, map_sub, tw, sub_self, inner_zero_right]

theorem parts (hF : Inside F) {q : Q} (one : ‖q‖ = 1) (x : V) : ‖x‖ ^ 2 = ‖F (step q q) x‖ ^ 2 + ‖other F q x‖ ^ 2 := by
  have h := norm_add_sq (𝕜 := ℂ) (F (step q q) x) (other F q x)
  rw [split hF one, map_zero, mul_zero, add_zero, other, add_sub_cancel] at h
  exact h

/-- The chance that the matter is not in the state `q` is the mean of a quantity of the matter. -/
theorem other_shows (hF : Inside F) {q : Q} (one : ‖q‖ = 1) (x : V) : ‖other F q x‖ ^ 2 = (⟪x, F (1 - step q q) x⟫_ℂ).re := by
  have e : F (1 - step q q) x = other F q x := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ, hF.add, hF.smul, hF.one, other]
    simp [sub_eq_add_neg]
  have h : ⟪x, other F q x⟫_ℂ = ⟪other F q x, other F q x⟫_ℂ := by
    conv_lhs => rw [show x = F (step q q) x + other F q x by rw [other, add_sub_cancel]]
    rw [inner_add_left]
    have : other F q (F (step q q) x + other F q x) = other F q x := by rw [show F (step q q) x + other F q x = x by rw [other, add_sub_cancel]]
    rw [this, split hF one, zero_add]
  rw [e, h, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- If the matter is nearly in the state `q`, then every quantity has nearly the mean of `q`. -/
theorem near_state (hF : Inside F) {q : Q} (one : ‖q‖ = 1) {B : Q →L[ℂ] Q} (small : ‖B‖ ≤ 1) (x : V) : ‖⟪x, F B x⟫_ℂ - ((‖x‖ ^ 2 : ℝ) : ℂ) * ⟪q, B q⟫_ℂ‖ ≤ 3 * (‖other F q x‖ * ‖x‖) := by
  set y := F (step q q) x with hy
  set r := other F q x with hr
  have st : adjoint (F (step q q)) = F (step q q) := by rw [← hF.star, step_self]
  have xe : x = y + r := by rw [hr, other, add_sub_cancel]
  have mid : ⟪y, F B y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) * ⟪q, B q⟫_ℂ := by
    have e : ⟪y, F B y⟫_ℂ = ⟪x, F (step q q * B * step q q) x⟫_ℂ := by
      rw [hF.mul, hF.mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ← hy, ← adjoint_inner_left (F (step q q)), st]
    have s : ⟪x, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
      nth_rewrite 1 [xe]
      rw [inner_add_left, ← inner_conj_symm r y, split hF one, map_zero, add_zero, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [e, squeeze, hF.smul, ContinuousLinearMap.smul_apply, ← hy, inner_smul_right, s, mul_comm]
  have sq := parts hF one x
  have e : ⟪x, F B x⟫_ℂ - ((‖x‖ ^ 2 : ℝ) : ℂ) * ⟪q, B q⟫_ℂ = ⟪y, F B r⟫_ℂ + ⟪r, F B x⟫_ℂ - ((‖r‖ ^ 2 : ℝ) : ℂ) * ⟪q, B q⟫_ℂ := by
    rw [sq, Complex.ofReal_add, add_mul, ← mid]
    nth_rewrite 1 [xe]
    rw [inner_add_left]
    nth_rewrite 1 [xe]
    rw [map_add, inner_add_right]
    ring
  have r1 : ‖r‖ ≤ ‖x‖ := by nlinarith [sq_nonneg ‖y‖, norm_nonneg r, norm_nonneg x]
  have y1 : ‖y‖ ≤ ‖x‖ := by nlinarith [sq_nonneg ‖r‖, norm_nonneg y, norm_nonneg x]
  have does : ∀ z, ‖F B z‖ ≤ ‖z‖ := fun z => ((F B).le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg z) ((hF.small B).trans small))
  have b1 : ‖⟪q, B q⟫_ℂ‖ ≤ 1 := by
    refine (norm_inner_le_norm (𝕜 := ℂ) q (B q)).trans ?_
    rw [one, one_mul]
    exact (B.le_opNorm q).trans (by rw [one, mul_one]; exact small)
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖⟪y, F B r⟫_ℂ‖ ≤ ‖r‖ * ‖x‖ := (norm_inner_le_norm (𝕜 := ℂ) y (F B r)).trans ((mul_le_mul y1 (does r) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
  have h2 : ‖⟪r, F B x⟫_ℂ‖ ≤ ‖r‖ * ‖x‖ := (norm_inner_le_norm (𝕜 := ℂ) r (F B x)).trans (mul_le_mul_of_nonneg_left (does x) (norm_nonneg _))
  have h3 : ‖((‖r‖ ^ 2 : ℝ) : ℂ) * ⟪q, B q⟫_ℂ‖ ≤ ‖r‖ * ‖x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_right (sq_nonneg _) b1).trans (by rw [_root_.sq]; exact mul_le_mul_of_nonneg_left r1 (norm_nonneg _))
  linarith [norm_add_le ⟪y, F B r⟫_ℂ ⟪r, F B x⟫_ℂ]

end one

section state
variable {κ : Type*} [Countable κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
variable {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {E : (Q →L[ℂ] Q) → (W →L[ℂ] W)} {a : κ → Q →L[ℂ] Q} {N : κ → ℕ} {s : Finset κ} {Φ : Field κ W} {T ε : ℝ} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} {ρ : J → κ → ℝ} {q : J → Q}

/-- **If the matter is nearly in one state in the whole, hardly anything about it changes in the histories.** -/
theorem stir_small (hE : Inside E) (h : Owned f R U E a N s Φ T ε χ w ρ q) {p : Q} (one : ‖p‖ = 1) {B : Q →L[ℂ] Q} (small : ‖B‖ ≤ 1) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) (e0 : 0 ≤ ε) :
    stir (fun _ => U) χ (beside (E B)) t ≤ 6 * √(‖other (fun X => beside (κ := κ) (E X)) p Φ‖ ^ 2 + 2 * ε) := by
  have hF := hE.next (κ := κ)
  set F := fun X : Q →L[ℂ] Q => beside (κ := κ) (E X)
  set η := ‖other F p Φ‖ ^ 2 + 2 * ε with hη
  have two : ‖(1 : Q →L[ℂ] Q) - step p p‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have : ‖step p p‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v => by
      rw [step_at, norm_smul, one, mul_one]
      exact (norm_inner_le_norm (𝕜 := ℂ) p v).trans (by rw [one])
    linarith [show ‖(1 : Q →L[ℂ] Q)‖ ≤ 1 from norm_id_le]
  have all : ∀ t, 0 ≤ t → t ≤ T → ∑ j, ‖other F p (U t (χ j))‖ ^ 2 ≤ η := fun t t0 tT => by
    have k := (Complex.abs_re_le_norm _).trans (h.shows t t0 tT (1 - step p p))
    rw [Complex.sub_re, Complex.re_sum] at k
    have e : ∑ j, ‖other F p (U t (χ j))‖ ^ 2 = ∑ j, (⟪U t (χ j), F (1 - step p p) (U t (χ j))⟫_ℂ).re := Finset.sum_congr rfl fun j _ => other_shows hF one _
    rw [e, hη, other_shows hF one]
    have := (abs_le.mp k).2
    have := mul_le_mul_of_nonneg_left two e0
    linarith
  have part : ∀ t, 0 ≤ t → t ≤ T → ∑ j, ‖other F p (U t (χ j))‖ * ‖χ j‖ ≤ √η := fun t t0 tT => by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    rw [h.chances, Real.sqrt_one, mul_one]
    exact Real.sqrt_le_sqrt (all t t0 tT)
  have each : ∀ j t, ‖mean U (χ j) (F B) t - ((‖χ j‖ ^ 2 : ℝ) : ℂ) * ⟪p, B p⟫_ℂ‖ ≤ 3 * (‖other F p (U t (χ j))‖ * ‖χ j‖) := fun j t => by
    have := near_state hF one small (U t (χ j))
    rwa [LinearIsometryEquiv.norm_map] at this
  calc stir (fun _ => U) χ (beside (E B)) t ≤ ∑ j, (3 * (‖other F p (U t (χ j))‖ * ‖χ j‖) + 3 * (‖other F p (U 0 (χ j))‖ * ‖χ j‖)) := Finset.sum_le_sum fun j _ => by
        refine le_trans ?_ (add_le_add (each j t) (each j 0))
        rw [← norm_neg (mean U (χ j) (F B) 0 - _)]
        refine le_trans (le_of_eq ?_) (norm_add_le _ _)
        congr 1; ring
    _ = 3 * ∑ j, ‖other F p (U t (χ j))‖ * ‖χ j‖ + 3 * ∑ j, ‖other F p (U 0 (χ j))‖ * ‖χ j‖ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 6 * √η := by linarith [part t t0 tT, part 0 le_rfl (t0.trans tT)]

/-- **So where the matter changes in the histories, it has no state of its own in the whole.** -/
theorem no_state (hE : Inside E) {c δ : ℝ} {i : κ} (d0 : 0 < δ) (d1 : δ ≤ 1) (h : Changes f R U E a N s Φ T (δ ^ 2 / 8) c i) {p : Q} (one : ‖p‖ = 1) :
    c / 6 * (⟪Φ, dim i (N i) Φ⟫_ℂ).re - δ ≤ ‖other (fun X => beside (κ := κ) (E X)) p Φ‖ := by
  obtain ⟨J, x, χ, w, ρ, q, own, B, b1, t, t0, tT, more⟩ := h
  have k := more.trans_le (stir_small hE own one b1 t0 tT (by positivity))
  set η := ‖other (fun X => beside (κ := κ) (E X)) p Φ‖ with hη
  have n0 : 0 ≤ η := norm_nonneg _
  have r : √(η ^ 2 + 2 * (δ ^ 2 / 8)) ≤ η + δ / 2 := by
    rw [show η + δ / 2 = √((η + δ / 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  nlinarith

end state

#print axioms step_twice
#print axioms split
#print axioms parts
#print axioms other_shows
#print axioms near_state
#print axioms stir_small
#print axioms no_state
end Notalone
