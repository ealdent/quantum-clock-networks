import Departs

/- The theorem `typical` is about questions with finitely many "yes" states, so the rest has finitely many states. The rest of a real universe has infinitely many. Here the question may have as many "yes" states as one
   likes. The energy operator is assumed to have no state of sharp energy, as in the equation of relativity for the universe of Kasner. -/
namespace Vast
open Carried Lawful Averaged Always Typical Untold Filter
open scoped InnerProductSpace Topology ComplexConjugate

variable {D J S : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [NormedAddCommGroup J] [InnerProductSpace ℂ J] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
variable {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ}

theorem symm (w : World V ι U H ψ) (x y : D) : ⟪ι x, H y⟫_ℂ = ⟪H x, ι y⟫_ℂ := by
  have a := (w.energy x).inner ℂ (w.energy y)
  simp only [(V _).inner_map_map, w.none] at a
  have := a.unique (hasDerivAt_const 0 ⟪ι x, ι y⟫_ℂ)
  rw [inner_smul_left, inner_smul_right, map_neg, Complex.conj_I] at this
  linear_combination Complex.I * this + (⟪ι x, H y⟫_ℂ - ⟪H x, ι y⟫_ℂ) * Complex.I_mul_I

/-- A state of sharp energy only turns its phase. So a universe that never comes back has no such state. -/
theorem free (w : World V ι U H ψ) (l : Leaves V ι) {x : D} (x0 : x ≠ 0) (κ : ℂ) : H x ≠ κ • ι x := fun h => by
  have n0 : ⟪ι x, ι x⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr fun z => x0 (ι.injective (by rw [z, map_zero]))
  have real : conj κ = κ := by
    have := symm w x x
    rw [h, inner_smul_left, inner_smul_right] at this
    exact (mul_right_cancel₀ n0 this).symm
  have d : ∀ t, HasDerivAt (fun t => ⟪ι x, V t (ι x)⟫_ℂ) (-Complex.I * κ * ⟪ι x, V t (ι x)⟫_ℂ) t := fun t => by
    have a : HasDerivAt (fun s => ⟪V (-t) (ι x), V s (ι x)⟫_ℂ) ⟪V (-t) (ι x), -Complex.I • H x⟫_ℂ 0 := by
      have := (hasDerivAt_const (0 : ℝ) (V (-t) (ι x))).inner ℂ (w.energy x)
      rwa [inner_zero_left, add_zero] at this
    have b := (show HasDerivAt (fun s => ⟪V (-t) (ι x), V s (ι x)⟫_ℂ) _ (t - t) by rwa [sub_self]).comp_sub_const t t
    refine (b.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · rw [h, adj w, neg_neg, map_smul, map_smul, inner_smul_right, inner_smul_right]; ring
    · show _ = ⟪V (-t) (ι x), V (s - t) (ι x)⟫_ℂ
      rw [adj w, neg_neg, ← w.add, add_sub_cancel]
  have z : ∀ t, HasDerivAt (fun t => conj ⟪ι x, V t (ι x)⟫_ℂ * ⟪ι x, V t (ι x)⟫_ℂ) 0 t := fun t => by
    have a : HasDerivAt (fun t => conj ⟪ι x, V t (ι x)⟫_ℂ) (conj (-Complex.I * κ * ⟪ι x, V t (ι x)⟫_ℂ)) t := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (d t))
    refine (a.mul (d t)).congr_deriv ?_
    rw [map_mul, map_mul, map_neg, Complex.conj_I, real]; ring
  have c := fun t => is_const_of_deriv_eq_zero (fun t => (z t).differentiableAt) (fun t => (z t).deriv) t 0
  have lim := ((Complex.continuous_conj.tendsto 0).comp (l x x)).mul (l x x)
  rw [map_zero, mul_zero] at lim
  have e : conj ⟪ι x, V 0 (ι x)⟫_ℂ * ⟪ι x, V 0 (ι x)⟫_ℂ = 0 := by
    have ne : (comap (fun t : ℝ => |t|) atTop).NeBot := comap_neBot fun s hs => by
      obtain ⟨T, hT⟩ := mem_atTop_sets.mp hs
      exact ⟨max T 0, by rw [abs_of_nonneg (le_max_right _ _)]; exact hT _ (le_max_left _ _)⟩
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun t => (c t).symm) lim
  rw [w.none] at e
  rcases mul_eq_zero.mp e with q | q
  · exact n0 ((map_eq_zero _).mp q)
  · exact n0 q

/-- Turn one "yes" state `e s` of the question to the new state `g`, and leave all "yes" states at right angles to it as they are. -/
theorem tilt (e : S →ₗᵢ[ℂ] D) {s : S} (s1 : ‖s‖ = 1) {g : D} (g1 : ‖g‖ = 1) (o : ∀ u, ⟪s, u⟫_ℂ = 0 → ⟪g, e u⟫_ℂ = 0) : ∃ e' : S →ₗᵢ[ℂ] D, ∀ u, e' u = e u + ⟪s, u⟫_ℂ • (g - e s) := by
  have ss : ⟪s, s⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, s1]; simp
  have gg : ⟪g, g⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, g1]; simp
  have ge : ∀ u, ⟪g, e u⟫_ℂ = ⟪s, u⟫_ℂ * ⟪g, e s⟫_ℂ := fun u => by
    have := o (u - ⟪s, u⟫_ℂ • s) (by rw [inner_sub_right, inner_smul_right, ss, mul_one, sub_self])
    rw [map_sub, map_smul, inner_sub_right, inner_smul_right] at this
    exact sub_eq_zero.mp this
  have eg : ∀ u, ⟪e u, g⟫_ℂ = conj ⟪s, u⟫_ℂ * conj ⟪g, e s⟫_ℂ := fun u => by rw [← inner_conj_symm, ge, map_mul]
  refine ⟨LinearMap.isometryOfInner (e.toLinearMap + LinearMap.toSpanSingleton ℂ D (g - e s) ∘ₗ innerₛₗ ℂ s) fun x y => ?_, fun u => rfl⟩
  show ⟪e x + ⟪s, x⟫_ℂ • (g - e s), e y + ⟪s, y⟫_ℂ • (g - e s)⟫_ℂ = _
  have h₁ : ⟪e x, g - e s⟫_ℂ = conj ⟪s, x⟫_ℂ * (conj ⟪g, e s⟫_ℂ - 1) := by rw [inner_sub_right, eg, e.inner_map_map, ← inner_conj_symm x s]; ring
  have h₂ : ⟪g - e s, e y⟫_ℂ = ⟪s, y⟫_ℂ * (⟪g, e s⟫_ℂ - 1) := by rw [inner_sub_left, ge, e.inner_map_map]; ring
  have h₃ : ⟪g - e s, g - e s⟫_ℂ = 2 - ⟪g, e s⟫_ℂ - conj ⟪g, e s⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, gg, e.inner_map_map, ss, ← inner_conj_symm (e s) g]; ring
  rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, h₁, h₂, h₃, e.inner_map_map]
  ring

variable [CompleteSpace S]

theorem right {x y : D} (h : ⟪x, y⟫_ℂ = 0) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), h, map_zero, mul_zero, add_zero]

/-- The part of a state among the "yes" states. -/
theorem part (e : S →ₗᵢ[ℂ] D) (x : D) : ∃ s : S, (∀ u, ⟪x - e s, e u⟫_ℂ = 0) ∧ ‖s‖ ≤ ‖x‖ := by
  let K := LinearMap.range e.toLinearMap
  have : CompleteSpace K := by
    have := (e.isometry.isUniformInducing.isComplete_range)
    exact this.completeSpace_coe
  obtain ⟨s, hs⟩ := Submodule.starProjection_apply_mem K x
  have hs : e s = K.starProjection x := hs
  have o : ∀ u, ⟪x - e s, e u⟫_ℂ = 0 := fun u => by
    rw [hs, ← inner_conj_symm, K.sub_starProjection_mem_orthogonal x (e u) ⟨u, rfl⟩, map_zero]
  refine ⟨s, o, ?_⟩
  have := right (o s)
  rw [sub_add_cancel, e.norm_map] at this
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [this]; linarith [sq_nonneg ‖x - e s‖])

/-- If the state of the universe has no finite length, there are arbitrarily short states at right angles to all "yes" states about which it says any given number `ζ`. -/
theorem short (long : ¬Continuous ψ) (e : S →ₗᵢ[ℂ] D) {φ : S} (rep : ∀ v, ⟪φ, v⟫_ℂ = ψ (e v)) (ζ : ℂ) {η : ℝ} (η0 : 0 < η) : ∃ x : D, (∀ u, ⟪x, e u⟫_ℂ = 0) ∧ ‖x‖ ≤ η ∧ ψ x = ζ := by
  obtain ⟨y, hy⟩ : ∃ y, (‖ζ‖ / η + 1 + ‖φ‖) * ‖y‖ < ‖ψ y‖ := by
    by_contra h; push_neg at h
    exact long (AddMonoidHomClass.continuous_of_bound ψ _ h)
  obtain ⟨s, o, hs⟩ := part e y
  let x := y - e s
  have nx : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have a : ⟪x, e s⟫_ℂ = 0 := o s
    have := right a
    rw [show x + e s = y from sub_add_cancel _ _] at this
    linarith [sq_nonneg ‖e s‖]
  have nx' : ‖x‖ ≤ ‖y‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp nx
  have big : (‖ζ‖ / η + 1) * ‖x‖ < ‖ψ x‖ := by
    have a : ‖ψ (e s)‖ ≤ ‖φ‖ * ‖y‖ := by rw [← rep]; exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
    have b : ‖ψ y‖ ≤ ‖ψ x‖ + ‖ψ (e s)‖ := by have := norm_add_le (ψ x) (ψ (e s)); rwa [← map_add, show x + e s = y from sub_add_cancel _ _] at this
    have c : (‖ζ‖ / η + 1) * ‖x‖ ≤ (‖ζ‖ / η + 1) * ‖y‖ := mul_le_mul_of_nonneg_left nx' (by positivity)
    linarith
  have p0 : 0 < ‖ψ x‖ := lt_of_le_of_lt (by positivity) big
  refine ⟨(ζ / ψ x) • x, fun u => by rw [inner_smul_left, o u, mul_zero], ?_, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (norm_pos_iff.mp p0)]⟩
  rw [norm_smul, norm_div, div_mul_eq_mul_div, div_le_iff₀ p0]
  have : ‖ζ‖ * ‖x‖ ≤ η * ((‖ζ‖ / η + 1) * ‖x‖) := by
    have : η * ((‖ζ‖ / η + 1) * ‖x‖) = ‖ζ‖ * ‖x‖ + η * ‖x‖ := by field_simp
    rw [this]; have : 0 ≤ η * ‖x‖ := by positivity
    linarith
  exact this.trans (mul_le_mul_of_nonneg_left big.le η0.le)

/-- The question sees no change: what the energy does to the state `φ` of the rest, seen by the question, is a number. -/
def Dull (ι : D →ₗᵢ[ℂ] J) (H : D →ₗ[ℂ] J) (e : S →ₗᵢ[ℂ] D) (φ : S) : Prop := ∃ k : ℂ, ∀ v, ⟪ι (e v), H (e φ)⟫_ℂ = k * ⟪v, φ⟫_ℂ

omit [CompleteSpace S] in
/-- What follows if all questions close to `e` see no change. Here `s` is turned, `v` is at right angles to `s` and to the state of the rest, and `x` is at right angles to all "yes" states. -/
theorem turned (e : S →ₗᵢ[ℂ] D) {φ : S} (rep : ∀ v, ⟪φ, v⟫_ℂ = ψ (e v)) {ε : ℝ}
    (dull : ∀ (e' : S →ₗᵢ[ℂ] D) (φ' : S), (∀ u, ‖e' u - e u‖ ≤ ε * ‖u‖) → (∀ v, ⟪φ', v⟫_ℂ = ψ (e' v)) → Dull ι H e' φ')
    {s v : S} (s1 : ‖s‖ = 1) (sv : ⟪s, v⟫_ℂ = 0) (pv : ⟪φ, v⟫_ℂ = 0) {x : D} (o : ∀ u, ⟪x, e u⟫_ℂ = 0) (xs : 2 * ‖x‖ ≤ ε) :
    (1 + ‖x‖ ^ 2 : ℂ) * ⟪ι (e v), H (e φ - ⟪s, φ⟫_ℂ • e s)⟫_ℂ + (⟪s, φ⟫_ℂ + conj (ψ x)) * (⟪ι (e v), H (e s)⟫_ℂ + ⟪ι (e v), H x⟫_ℂ) = 0 := by
  have ss : ⟪s, s⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, s1]; simp
  set N := ‖e s + x‖ with hN
  have N2 : N ^ 2 = 1 + ‖x‖ ^ 2 := by
    have a : ⟪x, e s⟫_ℂ = 0 := o s
    have := right a
    rw [add_comm x, e.norm_map, s1] at this
    rw [hN]; linarith
  have N0 : 0 < N := lt_of_le_of_ne (norm_nonneg _) fun z => by rw [← z] at N2; nlinarith [sq_nonneg ‖x‖]
  have Nc : (N : ℂ) ≠ 0 := by exact_mod_cast N0.ne'
  let g : D := (N : ℂ)⁻¹ • (e s + x)
  have g1 : ‖g‖ = 1 := by rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos N0]; exact inv_mul_cancel₀ N0.ne'
  obtain ⟨e', he⟩ := tilt e s1 g1 fun u hu => by rw [inner_smul_left, inner_add_left, e.inner_map_map, hu, o, add_zero, mul_zero]
  have close : ∀ u, ‖e' u - e u‖ ≤ ε * ‖u‖ := fun u => by
    rw [he, add_sub_cancel_left, norm_smul, mul_comm]
    have a : ‖⟪s, u⟫_ℂ‖ ≤ ‖u‖ := (norm_inner_le_norm _ _).trans (by rw [s1, one_mul])
    have b : ‖g - e s‖ ≤ ε := by
      have c : ‖g - (e s + x)‖ ≤ ‖x‖ := by
        have : g - (e s + x) = ((N : ℂ)⁻¹ - 1) • (e s + x) := by rw [sub_smul, one_smul]
        rw [this, norm_smul, ← hN]
        have : ((N : ℂ)⁻¹ - 1) = ((N⁻¹ - 1 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, ← abs_of_pos N0, ← abs_mul, abs_of_pos N0, sub_mul, inv_mul_cancel₀ N0.ne', one_mul]
        have h₁ : N ≤ 1 + ‖x‖ := (norm_add_le _ _).trans (by rw [e.norm_map, s1])
        have h₂ : 1 ≤ N := by nlinarith [sq_nonneg ‖x‖]
        rw [abs_of_nonpos (by linarith)]; linarith
      calc ‖g - e s‖ = ‖(g - (e s + x)) + x‖ := by congr 1; abel
        _ ≤ ‖g - (e s + x)‖ + ‖x‖ := norm_add_le _ _
        _ ≤ ε := by linarith
    exact mul_le_mul b a (norm_nonneg _) ((norm_nonneg _).trans b)
  let φ' := φ + (conj (ψ g) - ⟪s, φ⟫_ℂ) • s
  have psi : ψ (e s) = conj ⟪s, φ⟫_ℂ := by rw [← rep, inner_conj_symm]
  have rep' : ∀ v, ⟪φ', v⟫_ℂ = ψ (e' v) := fun v => by
    rw [he, map_add, map_smul, map_sub, psi, ← rep, inner_add_left, inner_smul_left, map_sub, Complex.conj_conj, smul_eq_mul]; ring
  obtain ⟨k, hk⟩ := dull e' φ' close rep'
  have a := hk v
  have vs : ⟪v, s⟫_ℂ = 0 := by rw [← inner_conj_symm, sv, map_zero]
  have vp : ⟪v, φ⟫_ℂ = 0 := by rw [← inner_conj_symm, pv, map_zero]
  have r₁ : e' v = e v := by rw [he, sv, zero_smul, add_zero]
  have r₂ : ⟪v, φ'⟫_ℂ = 0 := by rw [inner_add_right, inner_smul_right, vs, vp, mul_zero, add_zero]
  have r₃ : e' φ' = (e φ - ⟪s, φ⟫_ℂ • e s) + conj (ψ g) • g := by
    have : ⟪s, φ'⟫_ℂ = conj (ψ g) := by rw [inner_add_right, inner_smul_right, ss]; ring
    rw [he, this, map_add, map_smul, sub_smul, smul_sub]; abel
  have pg : ψ g = (N : ℂ)⁻¹ * (conj ⟪s, φ⟫_ℂ + ψ x) := by rw [map_smul, map_add, psi, smul_eq_mul]
  rw [r₁, r₂, r₃, mul_zero, map_add, inner_add_right, map_smul, inner_smul_right, pg] at a
  have hg : ⟪ι (e v), H g⟫_ℂ = (N : ℂ)⁻¹ * (⟪ι (e v), H (e s)⟫_ℂ + ⟪ι (e v), H x⟫_ℂ) := by rw [map_smul, inner_smul_right, map_add, inner_add_right]
  rw [hg, map_mul, map_add, Complex.conj_conj, map_inv₀, Complex.conj_ofReal] at a
  have N2c : (N : ℂ) ^ 2 = 1 + (‖x‖ : ℂ) ^ 2 := by exact_mod_cast N2
  rw [← N2c]
  field_simp at a
  linear_combination a

/-- **Almost every question sees change, however many "yes" states it has.** Near every question there is one that sees change, if the state of the universe has no finite length and no state has a sharp energy. The question needs
    two "yes" states or more, there may be infinitely many. -/
theorem near (w : World V ι U H ψ) (dense : DenseRange ι) (long : ¬Continuous ψ) (sharp : ∀ x : D, x ≠ 0 → ∀ κ : ℂ, H x ≠ κ • ι x) (two : ∀ u : S, ∃ v : S, v ≠ 0 ∧ ⟪u, v⟫_ℂ = 0)
    (e : S →ₗᵢ[ℂ] D) {φ : S} (rep : ∀ v, ⟪φ, v⟫_ℂ = ψ (e v)) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ (e' : S →ₗᵢ[ℂ] D) (φ' : S), (∀ u, ‖e' u - e u‖ ≤ ε * ‖u‖) ∧ (∀ v, ⟪φ', v⟫_ℂ = ψ (e' v)) ∧ ¬Dull ι H e' φ' := by
  by_contra none
  push_neg at none
  obtain ⟨v, v0, pv⟩ := two φ
  -- States `s` of length one at right angles to `v`.
  have key : ∀ s : S, ‖s‖ = 1 → ⟪s, v⟫_ℂ = 0 → ⟪ι (e v), H (e s)⟫_ℂ = 0 ∧ ⟪ι (e v), H (e φ - ⟪s, φ⟫_ℂ • e s)⟫_ℂ = 0 := fun s s1 sv => by
    have lim : ∀ ζ : ℂ, ⟪ι (e v), H (e φ - ⟪s, φ⟫_ℂ • e s)⟫_ℂ + (⟪s, φ⟫_ℂ + conj ζ) * ⟪ι (e v), H (e s)⟫_ℂ = 0 := fun ζ => by
      choose x ox nx px using fun n : ℕ => short long e rep ζ (η := min (ε / 2) (1 / ((n : ℝ) + 1))) (lt_min (by linarith) (by positivity))
      have x0 : Tendsto x atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (nx n).trans (min_le_right _ _)) tendsto_one_div_add_atTop_nhds_zero_nat
      have eq : ∀ n, (1 + ‖x n‖ ^ 2 : ℂ) * ⟪ι (e v), H (e φ - ⟪s, φ⟫_ℂ • e s)⟫_ℂ + (⟪s, φ⟫_ℂ + conj ζ) * (⟪ι (e v), H (e s)⟫_ℂ + ⟪H (e v), ι (x n)⟫_ℂ) = 0 := fun n => by
        have := turned e rep (fun e' φ' => none e' φ') s1 sv pv (ox n) (by have := (nx n).trans (min_le_left _ _); linarith)
        rwa [px, symm w (e v) (x n)] at this
      have c : Continuous fun y : D => (1 + ‖y‖ ^ 2 : ℂ) * ⟪ι (e v), H (e φ - ⟪s, φ⟫_ℂ • e s)⟫_ℂ + (⟪s, φ⟫_ℂ + conj ζ) * (⟪ι (e v), H (e s)⟫_ℂ + ⟪H (e v), ι y⟫_ℂ) := by
        have := ι.continuous
        fun_prop
      have := tendsto_nhds_unique (((c.tendsto 0).comp x0).congr eq) tendsto_const_nhds
      simpa using this
    have a := lim 0
    have b := lim 1
    rw [map_zero, add_zero] at a
    rw [map_one] at b
    have m : ⟪ι (e v), H (e s)⟫_ℂ = 0 := by linear_combination b - a
    exact ⟨m, by rwa [m, mul_zero, add_zero] at a⟩
  obtain ⟨s₀, s₀0, vs⟩ := two v
  have n0 : ‖s₀‖ ≠ 0 := norm_ne_zero_iff.mpr s₀0
  let s : S := ((‖s₀‖ : ℂ))⁻¹ • s₀
  have s1 : ‖s‖ = 1 := by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ n0]
  have sv : ⟪s, v⟫_ℂ = 0 := by rw [inner_smul_left, ← inner_conj_symm, vs, map_zero, mul_zero]
  obtain ⟨m₁, m₂⟩ := key s s1 sv
  -- What lies at right angles to all "yes" states does not see `v` either.
  have small : ∀ x : D, (∀ u, ⟪x, e u⟫_ℂ = 0) → 2 * ‖x‖ ≤ ε → (⟪s, φ⟫_ℂ + conj (ψ x)) * ⟪ι (e v), H x⟫_ℂ = 0 := fun x ox nx => by
    have := turned e rep (fun e' φ' => none e' φ') s1 sv pv ox nx
    rwa [m₁, m₂, mul_zero, zero_add, zero_add] at this
  have seen : ∀ x : D, (∀ u, ⟪x, e u⟫_ℂ = 0) → ψ x ≠ 0 → ⟪ι (e v), H x⟫_ℂ = 0 := fun x ox px => by
    by_contra q
    let r : ℝ := ε / (2 * ‖x‖ + 1)
    have r0 : 0 < r := by positivity
    have rs : ∀ t : ℝ, 0 < t → t ≤ r → ⟪s, φ⟫_ℂ + t * conj (ψ x) = 0 := fun t t0 tr => by
      have := small ((t : ℂ) • x) (fun u => by rw [inner_smul_left, ox, mul_zero]) (by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos t0]
        have h : t * (2 * ‖x‖ + 1) ≤ ε := (le_div_iff₀ (by positivity)).mp tr
        nlinarith)
      rw [map_smul ψ, map_smul H, inner_smul_right, smul_eq_mul, map_mul (starRingEnd ℂ), Complex.conj_ofReal] at this
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd ((mul_eq_zero.mp h).resolve_left (by exact_mod_cast t0.ne')) q
    have a := rs r r0 le_rfl
    have b := rs (r / 2) (by linarith) (by linarith)
    have : ((r / 2 : ℝ) : ℂ) * conj (ψ x) = 0 := by push_cast at b ⊢; linear_combination a - b
    rcases mul_eq_zero.mp this with h | h
    · have : r / 2 = 0 := by exact_mod_cast h
      linarith
    · exact px ((map_eq_zero _).mp h)
  have all : ∀ x : D, (∀ u, ⟪x, e u⟫_ℂ = 0) → ⟪ι (e v), H x⟫_ℂ = 0 := fun x ox => by
    by_cases px : ψ x = 0
    · obtain ⟨y, oy, -, py⟩ := short long e rep 1 one_pos
      have a := seen y oy (by rw [py]; exact one_ne_zero)
      have b := seen (x + y) (fun u => by rw [inner_add_left, ox, oy, add_zero]) (by rw [map_add, px, py, zero_add]; exact one_ne_zero)
      rwa [map_add, inner_add_right, a, add_zero] at b
    · exact seen x ox px
  -- So `e v` is a state of sharp energy.
  have vv : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr v0
  set κ := ⟪ι (e v), H (e v)⟫_ℂ / ⟪v, v⟫_ℂ with hκ
  have eq : ∀ y : D, ⟪H (e v), ι y⟫_ℂ = κ * ⟪ι (e v), ι y⟫_ℂ := fun y => by
    obtain ⟨u, ou, -⟩ := part e y
    let u' := u - (⟪v, u⟫_ℂ / ⟪v, v⟫_ℂ) • v
    have o' : ⟪v, u'⟫_ℂ = 0 := by rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ vv, sub_self]
    have h' : ⟪ι (e v), H (e u')⟫_ℂ = 0 := by
      by_cases z : u' = 0
      · rw [z, map_zero, map_zero, inner_zero_right]
      · have nz : ‖u'‖ ≠ 0 := norm_ne_zero_iff.mpr z
        have := (key (((‖u'‖ : ℂ))⁻¹ • u') (by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ nz]) (by rw [inner_smul_left, ← inner_conj_symm, o', map_zero, mul_zero])).1
        rw [map_smul, map_smul, inner_smul_right] at this
        exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero (by exact_mod_cast nz))
    have ye : y = (y - e u) + e u' + (⟪v, u⟫_ℂ / ⟪v, v⟫_ℂ) • e v := by rw [map_sub, map_smul]; abel
    have l : ⟪ι (e v), ι y⟫_ℂ = ⟪v, u⟫_ℂ := by
      have := ou v
      rw [ι.inner_map_map, ← sub_add_cancel y (e u), inner_add_right, e.inner_map_map, ← inner_conj_symm, this, map_zero, zero_add]
    rw [← symm w, l]
    conv_lhs => rw [ye]
    rw [map_add, map_add, map_smul, inner_add_right, inner_add_right, inner_smul_right, h', all _ ou, hκ]
    field_simp
    ring
  refine sharp (e v) (fun z => v0 (e.injective (by rw [z, map_zero]))) (conj κ) ?_
  have : ∀ z : J, ⟪H (e v) - conj κ • ι (e v), z⟫_ℂ = 0 := fun z => by
    have c : (fun z : J => ⟪H (e v) - conj κ • ι (e v), z⟫_ℂ) = fun _ => 0 := dense.equalizer (by fun_prop) continuous_const (funext fun y => by
      show ⟪H (e v) - conj κ • ι (e v), ι y⟫_ℂ = 0
      rw [inner_sub_left, inner_smul_left, Complex.conj_conj, eq, sub_self])
    exact congrFun c z
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (this _))

instance (a : S →ₗᵢ[ℂ] J) : CompleteSpace (LinearMap.range a.toLinearMap) := a.isometry.isUniformInducing.isComplete_range.completeSpace_coe

/-- The question whose "yes" states are the states `e u`, moved by the symmetry. -/
noncomputable def ask (V : ℝ → J →ₗᵢ[ℂ] J) (ι : D →ₗᵢ[ℂ] J) (e : S →ₗᵢ[ℂ] D) (t : ℝ) : J →ₗ[ℂ] J :=
  (V t).toLinearMap ∘ₗ ((LinearMap.range (ι.comp e).toLinearMap).starProjection : J →ₗ[ℂ] J) ∘ₗ (V (-t)).toLinearMap

/-- **Time with a rest of any size.** Take a universe that never comes back, in an unchanging state of no finite length. Let `e` be a question with two "yes" states or more, there may be infinitely many, that finds a state `φ` of the
    rest. As near to it as one likes there is a question `e'` that sees time. It supplies a rule `P` that says what is the same state of the rest at different readings and an energy `h` of the rest. The rest has a history `φ' t` that holds
    all that the state of the universe says at each reading, obeys Schrödinger's equation, and is not one state for ever. -/
theorem vast (w : World V ι U H ψ) (dense : DenseRange ι) (long : ¬Continuous ψ) (l : Leaves V ι) (two : ∀ u : S, ∃ v : S, v ≠ 0 ∧ ⟪u, v⟫_ℂ = 0) (e : S →ₗᵢ[ℂ] D) {φ : S} (rep : ∀ v, ⟪φ, v⟫_ℂ = ψ (e v)) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ e' : S →ₗᵢ[ℂ] D, (∀ u, ‖e' u - e u‖ ≤ ε * ‖u‖) ∧ ∃ (P : ℝ → S →ₗᵢ[ℂ] J) (h : S →L[ℂ] S) (φ' : ℝ → S) (p : ℝ → S → D),
      Rule (ask V ι e') Set.univ P ∧ (∀ u, P 0 u = ι (e' u)) ∧ (∀ u v, ⟪h u, v⟫_ℂ = -⟪u, h v⟫_ℂ) ∧ (∀ t v, ι (p t v) = P t v ∧ ⟪φ' t, v⟫_ℂ = ψ (p t v)) ∧
        (∀ t, HasDerivAt φ' (h (φ' t)) t) ∧ ¬∃ z : ℝ → ℂ, ∀ t, φ' t = z t • φ' 0 := by
  obtain ⟨e', φ₀, close, rep', no⟩ := near w dense long (fun x x0 κ => free w l x0 κ) two e rep ε0
  refine ⟨e', close, ?_⟩
  let K := LinearMap.range (ι.comp e').toLinearMap
  have back : ∀ t x, V (-t) (V t x) = x := fun t x => by rw [← w.add, neg_add_cancel, w.none]
  have hE : ∀ t x, ask V ι e' t x = V t (K.starProjection (V (-t) x)) := fun _ _ => rfl
  have sy : ∀ x y, ⟪K.starProjection x, y⟫_ℂ = ⟪x, K.starProjection y⟫_ℂ := fun x y => K.starProjection_isSymmetric x y
  have E0 : ∀ x, ask V ι e' 0 x = K.starProjection x := fun x => by rw [hE, neg_zero, w.none, w.none]
  have q : Asks (ask V ι e') := ⟨fun t x => by rw [hE t (ask V ι e' t x), hE, back, Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)], fun t x y => by
    rw [hE, hE, adj w, sy, adj w, neg_neg]⟩
  have m : Moves (ask V ι e') V := ⟨w.none, w.add, fun t s x => by
    have : V (-(s + t)) (V t x) = V (-s) x := by rw [← w.add, show -(s + t) + t = -s by ring]
    rw [hE, hE, this, add_comm s t, w.add]⟩
  have yes : ∀ u : S, ask V ι e' 0 (ι (e' u)) = ι (e' u) := fun u => by rw [E0]; exact Submodule.starProjection_eq_self_iff.mpr ⟨u, rfl⟩
  have onto : ∀ x, ask V ι e' 0 x = x → ∃ u : S, ι (e' u) = x := fun x hx => by rw [E0] at hx; exact Submodule.starProjection_eq_self_iff.mp hx
  obtain ⟨P, h, φ', p, a₁, a₂, a₃, a₄, a₅, -, a₇⟩ := core w e' q m yes onto rep'
  exact ⟨P, h, φ', p, a₁, a₂, a₃, a₄, a₅, fun z => no (a₇ z)⟩

#print axioms free
#print axioms tilt
#print axioms short
#print axioms turned
#print axioms near
#print axioms vast
end Vast
