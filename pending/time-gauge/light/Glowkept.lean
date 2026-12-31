import Howstrong

/- **The force of the light in the histories, at every time.** A state `Φ` that never changes is divided into histories (`Nearlykept.Shown`). Take any matter that acts on the waves, with the interaction `pull b m r s`. This interaction takes quanta out of the waves and puts them in. What it makes of the histories at a later time `t` has the same size as what it makes of `Φ`, up to a small error (`later`). `Howstrong` says this at the time zero, and only for the part that takes quanta. -/
namespace Glowkept
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Within Unfolds Matched Allwaves Inlight ContinuousLinearMap
open Strength Nearlykept

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {ι : Type*} {A : Type*} [Fintype A] {L : ℕ} {Y : V →L[ℂ] V}
  {U₀ U U₁ U₂ : ℝ → V ≃ₗᵢ[ℂ] V} {b v r m : ι → V →L[ℂ] V} {ω ω' : ι → ℝ} {η κ G : ℝ} {s : Finset ι} {Φ : V} {q : A → V →L[ℂ] V}

/-- The size of the whole interaction. -/
theorem pull_size (h : Strong U₁ U₂ b m r ω' η s) (hG : ∑ i ∈ s, ‖m i‖ ≤ G) : ‖pull b m r s‖ ≤ 2 * G := by
  have each : ∀ i ∈ s, ‖m i * b i * r i + adjoint (m i * b i * r i)‖ ≤ 2 * ‖m i‖ := fun i _ => by
    have e : ‖m i * b i * r i‖ ≤ ‖m i‖ := (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans (by
      rw [mul_assoc]
      exact mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (h.small i) (norm_nonneg _) (h.capped i))))
    refine (norm_add_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    linarith
  refine (norm_sum_le_of_le _ each).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hG zero_le_two

omit [InnerProductSpace ℂ V] [CompleteSpace V] in
/-- Two lengths that are near each other have nearly the same squares. -/
theorem squares_near {u w : V} {C e : ℝ} (hu : ‖u‖ ≤ C) (hw : ‖w‖ ≤ C) (near : ‖u - w‖ ≤ e) : |‖u‖ ^ 2 - ‖w‖ ^ 2| ≤ 2 * C * e := by
  have a := (abs_norm_sub_norm_le u w).trans near
  rw [show ‖u‖ ^ 2 - ‖w‖ ^ 2 = (‖u‖ - ‖w‖) * (‖u‖ + ‖w‖) by ring, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg w))]
  nlinarith [mul_le_mul a (add_le_add hu hw) (by positivity) ((abs_nonneg _).trans a)]

variable [DecidableEq ι]

/-- **The interaction makes nearly the same of the state after some steps and after the question.** -/
theorem asked (h' : Strong U₁ U₂ b m r ω' η s) (hq' : Sorts U₁ b m r s q κ) (one : ‖Φ‖ = 1) (k0 : 0 ≤ κ) (n0 : 0 ≤ η) (whole : ∀ i x, r i x = adjoint (b i) (b i (r i x))) (hG : ∑ i ∈ s, ‖m i‖ ≤ G) (hY : Word (fun i => adjoint (b i)) L s Y) :
    |∑ a, ‖pull b m r s (q a (Y Φ))‖ ^ 2 - ‖pull b m r s Φ‖ ^ 2| ≤ 2 * (2 * G) * (G * (2 * κ) + G * (2 * (L * η))) := by
  have G0 : 0 ≤ G := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hG
  have iso := word_whole h'.keeps hY
  have y1 : ‖Y Φ‖ = 1 := (same_len iso Φ).trans one
  have size := pull_size h' hG
  have bound : ∀ u, ‖pull b m r s u‖ ≤ 2 * G * ‖u‖ := fun u => ((pull b m r s).le_opNorm u).trans (mul_le_mul_of_nonneg_right size (norm_nonneg _))
  have C0 : 0 ≤ 2 * G := by positivity
  have b1 : ‖pull b m r s (Y Φ)‖ ≤ 2 * G := (bound _).trans_eq (by rw [y1, mul_one])
  have b2 : ‖Y (pull b m r s Φ)‖ ≤ 2 * G := (same_len iso _).trans_le ((bound _).trans_eq (by rw [one, mul_one]))
  have s1 : ∑ a, ‖pull b m r s (q a (Y Φ))‖ ^ 2 ≤ (2 * G) ^ 2 := by
    refine (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (bound _) 2).trans_eq ?_
    simp only [mul_pow]
    rw [← Finset.mul_sum, hq'.parts, y1, one_pow, mul_one]
  have s2 : ∑ a, ‖q a (pull b m r s (Y Φ))‖ ^ 2 ≤ (2 * G) ^ 2 := by
    rw [hq'.parts]
    exact pow_le_pow_left₀ (norm_nonneg _) b1 2
  have sh := hq'.shaken h' k0 (Y Φ)
  rw [y1, mul_one] at sh
  have t1 := sizes_near C0 (by positivity : 0 ≤ G * (2 * κ)) s1 s2 (by
    refine (Finset.sum_congr rfl fun a _ => ?_).trans_le (sh.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hG (by positivity)) 2))
    rw [ContinuousLinearMap.sub_apply, norm_sub_rev]; rfl)
  rw [hq'.parts] at t1
  have d := h'.disturbed (word_more hY) one (ε := 0) fun i _ => by rw [← whole i Φ, sub_self, norm_zero]
  rw [zero_add] at d
  have t2 := squares_near b1 b2 (e := G * (2 * (L * η))) (by
    rw [norm_sub_rev]
    exact d.trans (mul_le_mul_of_nonneg_right hG (by positivity)))
  rw [same_len iso] at t2
  refine (abs_sub_le _ (‖pull b m r s (Y Φ)‖ ^ 2) _).trans ?_
  linarith

/-- **The light in the histories acts as strongly as in the state, at every time.** Matter that acts on the waves by the operators `m i` is given. Its interaction with the waves makes of the histories at the time `t` something of the same size as of the state `Φ`. -/
theorem later {J : Type} [Fintype J] {χ : J × A → V} (sh : Shown b s L q Φ χ) (h : Strong U₀ U b v r ω η s) (hq : Sorts U₀ b v r s q κ) (h' : Strong U₁ U₂ b m r ω' η s) (hq' : Sorts U₁ b m r s q κ) (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) (k0 : 0 ≤ κ) (n0 : 0 ≤ η)
    (whole : ∀ i x, r i x = adjoint (b i) (b i (r i x))) (hG : ∑ i ∈ s, ‖m i‖ ≤ G) {T ν : ℝ} (hν : T * ((∑ i ∈ s, ‖v i‖) * (0 + 2 * (L * η + κ))) ≤ ν) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) :
    |∑ x, ‖pull b m r s (U t (χ x))‖ ^ 2 - ‖pull b m r s Φ‖ ^ 2| ≤ 2 * (2 * G) * (2 * G * ν + (G * (2 * κ) + G * (2 * (L * η)))) := by
  have G0 : 0 ≤ G := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hG
  have C0 : 0 ≤ 2 * G := by positivity
  have ν0 : 0 ≤ ν := le_trans (mul_nonneg (t0.trans tT) (by positivity)) hν
  have size := pull_size h' hG
  have bound : ∀ u, ‖pull b m r s u‖ ≤ 2 * G * ‖u‖ := fun u => ((pull b m r s).le_opNorm u).trans (mul_le_mul_of_nonneg_right size (norm_nonneg _))
  let X : V →L[ℂ] V := pull b m r s * ((U t).toContinuousLinearEquiv : V →L[ℂ] V)
  have hX : ∀ u, X u = pull b m r s (U t u) := fun _ => rfl
  have k := sh X X ((‖pull b m r s Φ‖ ^ 2 : ℝ) : ℂ) (2 * (2 * G) * (2 * G * ν + (G * (2 * κ) + G * (2 * (L * η))))) fun Y hY => by
    have iso := word_whole h.keeps hY
    have y1 : ‖Y Φ‖ = 1 := (same_len iso Φ).trans one
    obtain ⟨τ, τ1, hτ⟩ := h.returns hq k0 n0 one le_rfl (fun t _ _ i _ => by rw [← whole i (U t Φ), sub_self, norm_zero]) hν hY t0 tT
    obtain ⟨p, hp⟩ := rest t
    have p1 : ‖p‖ = 1 := by
      have e := congrArg norm hp
      rwa [LinearIsometryEquiv.norm_map, norm_smul, one, mul_one, eq_comm] at e
    have same : ∀ a, ‖pull b m r s (τ • q a (Y (U t Φ)))‖ = ‖pull b m r s (q a (Y Φ))‖ := fun a => by
      rw [hp]
      simp only [map_smul, norm_smul, τ1, p1, one_mul]
    have s1 : ∑ a, ‖pull b m r s (U t (q a (Y Φ)))‖ ^ 2 ≤ (2 * G) ^ 2 := by
      refine (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (bound _) 2).trans_eq ?_
      simp only [mul_pow, LinearIsometryEquiv.norm_map]
      rw [← Finset.mul_sum, hq.parts, y1, one_pow, mul_one]
    have s2 : ∑ a, ‖pull b m r s (τ • q a (Y (U t Φ)))‖ ^ 2 ≤ (2 * G) ^ 2 := by
      simp only [same]
      refine (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (bound _) 2).trans_eq ?_
      simp only [mul_pow]
      rw [← Finset.mul_sum, hq.parts, y1, one_pow, mul_one]
    have s3 : ∑ a, ‖pull b m r s (U t (q a (Y Φ))) - pull b m r s (τ • q a (Y (U t Φ)))‖ ^ 2 ≤ (2 * G * ν) ^ 2 := by
      refine (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (?_ : _ ≤ 2 * G * ‖U t (q a (Y Φ)) - τ • q a (Y (U t Φ))‖) 2).trans ?_
      · rw [← map_sub]; exact bound _
      · simp only [mul_pow]
        rw [← Finset.mul_sum, ← mul_pow]
        exact mul_le_mul_of_nonneg_left hτ (sq_nonneg _)
    have t1 := sizes_near C0 (by positivity) s1 s2 s3
    simp only [same] at t1
    have t2 := asked h' hq' one k0 n0 whole hG hY
    have e : ∑ a, ⟪X (q a (Y Φ)), X (q a (Y Φ))⟫_ℂ - ((‖pull b m r s Φ‖ ^ 2 : ℝ) : ℂ) = ((∑ a, ‖pull b m r s (U t (q a (Y Φ)))‖ ^ 2 - ‖pull b m r s Φ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_sum]
      simp only [sq_inner, hX]
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    refine (abs_sub_le _ (∑ a, ‖pull b m r s (q a (Y Φ))‖ ^ 2) _).trans ?_
    linarith
  have e : ∑ x, ⟪X (χ x), X (χ x)⟫_ℂ - ((‖pull b m r s Φ‖ ^ 2 : ℝ) : ℂ) = ((∑ x, ‖pull b m r s (U t (χ x))‖ ^ 2 - ‖pull b m r s Φ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_sum]
    simp only [sq_inner, hX]
  rwa [e, Complex.norm_real, Real.norm_eq_abs] at k

#print axioms pull_size
#print axioms squares_near
#print axioms asked
#print axioms later
end Glowkept
