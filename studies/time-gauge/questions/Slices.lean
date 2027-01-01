import Always
import Solve

/- In general relativity the commutator of two constraints depends on the metric. The symmetries do not form a group, and there are many ways to go from one slice to the next. Take any one of them: a path of symmetries
   `V t`, which need not be a group. It moves one question `F` to the questions `E t`. -/
namespace Slices
open Carried Averaged Set Filter
open scoped InnerProductSpace Topology

variable {J S : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- A path of symmetries and one question. `c` puts the states of the rest into the question, and `K t u` is the rate at which the path changes the state `u`. -/
structure Path (F : J →ₗ[ℂ] J) (V : ℝ → (J ≃ₗᵢ[ℂ] J)) (c : S →ₗᵢ[ℂ] J) (K : ℝ → S → J) : Prop where
  twice : ∀ x, F (F x) = F x
  both : ∀ x y, ⟪F x, y⟫_ℂ = ⟪x, F y⟫_ℂ
  yes : ∀ u, F (c u) = c u
  onto : ∀ x, F x = x → ∃ u, c u = x
  cont : ∀ z, Continuous fun t => V t z
  rate : ∀ t u, HasDerivAt (fun t => V t (c u)) (K t u) t
  smooth : ∀ u, Continuous fun t => K t u

/-- The questions along the path. -/
def ask (F : J →ₗ[ℂ] J) (V : ℝ → (J ≃ₗᵢ[ℂ] J)) (t : ℝ) : J →ₗ[ℂ] J := (V t).toLinearEquiv.toLinearMap ∘ₗ F ∘ₗ (V t).symm.toLinearEquiv.toLinearMap

variable {F : J →ₗ[ℂ] J} {V : ℝ → (J ≃ₗᵢ[ℂ] J)} {c : S →ₗᵢ[ℂ] J} {K : ℝ → S → J}

theorem ask_apply (t : ℝ) (x : J) : ask F V t x = V t (F ((V t).symm x)) := rfl

theorem shrinks (p : Path F V c K) (x : J) : ‖F x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  by_cases z : ‖F x‖ = 0
  · rw [z]; exact norm_nonneg _
  have : ‖F x‖ * ‖F x‖ ≤ ‖F x‖ * ‖x‖ := by
    calc ‖F x‖ * ‖F x‖ = ‖⟪F x, F x⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq]
      _ = ‖⟪F x, x⟫_ℂ‖ := by rw [← p.both (F x) x, p.twice]
      _ ≤ _ := norm_inner_le_norm _ _
  exact le_of_mul_le_mul_left this (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z))

/-- What the question lets through of the change, seen from the start: a bounded operator `h t` for each `t`. -/
theorem energies [CompleteSpace S] (p : Path F V c K) : ∃ h : ℝ → S →L[ℂ] S, (∀ t u, c (h t u) = F ((V t).symm (K t u))) ∧ (∀ t u v, ⟪h t u, v⟫_ℂ = -⟪u, h t v⟫_ℂ) ∧ ∀ u, Continuous fun t => h t u := by
  have one : ∀ t, ∃ h : S →L[ℂ] S, (∀ u, c (h u) = F ((V t).symm (K t u))) ∧ ∀ u v, ⟪h u, v⟫_ℂ = -⟪u, h v⟫_ℂ := fun t => by
    choose f hf using fun u => p.onto (F ((V t).symm (K t u))) (p.twice _)
    have addK : ∀ u v, K t (u + v) = K t u + K t v := fun u v => (p.rate t (u + v)).unique (by simpa only [map_add] using (p.rate t u).add (p.rate t v))
    have smulK : ∀ (z : ℂ) u, K t (z • u) = z • K t u := fun z u => (p.rate t (z • u)).unique (by simpa only [map_smul] using (p.rate t u).const_smul z)
    let g : S →ₗ[ℂ] S :=
      { toFun := f
        map_add' := fun u v => c.injective (by rw [map_add, hf, hf, hf, addK, map_add, map_add])
        map_smul' := fun z u => c.injective (by rw [map_smul, hf, hf, smulK, map_smul, map_smul, RingHom.id_apply]) }
    have hg : ∀ u, c (g u) = F ((V t).symm (K t u)) := hf
    have skew : ∀ u v, ⟪g u, v⟫_ℂ = -⟪u, g v⟫_ℂ := fun u v => by
      have a := (p.rate t u).inner ℂ (p.rate t v)
      simp only [LinearIsometryEquiv.inner_map_map, LinearIsometry.inner_map_map] at a
      have b := a.unique (hasDerivAt_const t ⟪u, v⟫_ℂ)
      have e₁ : ⟪g u, v⟫_ℂ = ⟪K t u, V t (c v)⟫_ℂ := by rw [← c.inner_map_map, hg, p.both, p.yes, ← (V t).inner_map_map, (V t).apply_symm_apply]
      have e₂ : ⟪u, g v⟫_ℂ = ⟪V t (c u), K t v⟫_ℂ := by rw [← c.inner_map_map, hg, ← p.both, p.yes, ← (V t).inner_map_map, (V t).apply_symm_apply]
      rw [e₁, e₂]; exact eq_neg_of_add_eq_zero_right b
    have sym : (Complex.I • g).IsSymmetric := fun u v => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, skew, Complex.conj_I]; ring
    have cont : Continuous g := by
      have : (g : S → S) = fun u => (-Complex.I) • (Complex.I • g) u := funext fun u => by rw [LinearMap.smul_apply, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      rw [this]; exact sym.continuous.const_smul _
    exact ⟨⟨g, cont⟩, hg, skew⟩
  choose h hh skew using one
  refine ⟨h, hh, skew, fun u => ?_⟩
  refine c.isometry.isUniformInducing.isInducing.continuous_iff.mpr ?_
  have back : Continuous fun t => (V t).symm (K t u) := by
    rw [continuous_iff_continuousAt]
    intro t
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have a := tendsto_iff_norm_sub_tendsto_zero.mp ((p.smooth u).tendsto t)
    have b := tendsto_iff_norm_sub_tendsto_zero.mp ((p.cont ((V t).symm (K t u))).tendsto t)
    simp only [(V t).apply_symm_apply] at b
    refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) (by simpa using a.add b)
    calc ‖(V s).symm (K s u) - (V t).symm (K t u)‖ = ‖V s ((V s).symm (K s u) - (V t).symm (K t u))‖ := ((V s).norm_map _).symm
      _ = ‖(K s u - K t u) - (V s ((V t).symm (K t u)) - K t u)‖ := by rw [map_sub, (V s).apply_symm_apply]; congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have := (F.mkContinuous 1 (shrinks p)).continuous.comp back
  refine this.congr fun t => ?_
  exact (hh t u).symm

/-- **Time along any path of slices.** Let a path of symmetries of the universe change one yes/no question smoothly. Then the questions along the path supply one rule `P` that compares the rest at different slices, and
    each slice has an energy `g t` of the rest, the average of what moves the universe at that slice. In every state that the path leaves unchanged, the rest obeys Schrödinger's equation with this energy. -/
theorem slices [CompleteSpace S] (p : Path F V c K) :
    ∃ (P : ℝ → S →ₗᵢ[ℂ] J) (g : ℝ → S → S), Rule (ask F V) univ P ∧ (∀ u, P 0 u = V 0 (c u)) ∧ (∀ t u v, ⟪g t u, v⟫_ℂ = -⟪u, g t v⟫_ℂ) ∧
      (∀ t u, ∃ x, HasDerivAt (fun s => V s ((V t).symm (P t u))) x t ∧ ask F V t x = P t (g t u)) ∧
      ∀ Ψ, (∀ t, V t Ψ = Ψ) → ∃ ψ : ℝ → S, (∀ t, ask F V t Ψ = P t (ψ t)) ∧ ∀ t, HasDerivAt ψ (g t (ψ t)) t := by
  obtain ⟨h, hh, skew, ch⟩ := energies p
  -- Solutions of the law that runs backwards.
  let Sol : (ℝ → S) → Prop := fun y => ∀ t, HasDerivAt y (-h t (y t)) t
  have len : ∀ {y}, Sol y → ∀ s t, ‖y s‖ = ‖y t‖ := fun {y} hy s t => by
    have d : ∀ t, HasDerivAt (fun t => ⟪y t, y t⟫_ℂ) 0 t := fun t => by
      have := (hy t).inner ℂ (hy t)
      rwa [inner_neg_left, inner_neg_right, skew, neg_neg, neg_add_cancel] at this
    have e := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) s t
    rw [@norm_eq_sqrt_re_inner ℂ, e, ← @norm_eq_sqrt_re_inner ℂ]
  have lin : ∀ {y z} (a b : ℂ), Sol y → Sol z → Sol fun t => a • y t + b • z t := fun {y z} a b hy hz t => by
    refine (((hy t).const_smul a).add ((hz t).const_smul b)).congr_deriv ?_
    rw [map_add, map_smul, map_smul, smul_neg, smul_neg, neg_add]
  have uniq : ∀ {y z}, Sol y → Sol z → ∀ s, y s = z s → ∀ t, y t = z t := fun {y z} hy hz s e t => by
    have := len (lin 1 (-1) hy hz) t s
    simp only [one_smul, neg_smul, e, add_neg_cancel, norm_zero, norm_eq_zero] at this
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact this)
  have ex : ∀ s u, ∃ y, y s = u ∧ Sol y := fun s u => by
    obtain ⟨y, y0, hy⟩ := Solve.exists_at (A := fun t => -(h t).restrictScalars ℝ) (fun u => (ch u).neg) s u
    exact ⟨y, y0, hy⟩
  choose y y0 hy using ex
  let Y : ℝ → (S ≃ₗᵢ[ℂ] S) := fun t =>
    { toFun := fun u => y 0 u t
      invFun := fun v => y t v 0
      left_inv := fun u => (uniq (hy t _) (hy 0 u) t (y0 t _) 0).trans (y0 0 u)
      right_inv := fun v => (uniq (hy 0 _) (hy t v) 0 (y0 0 _) t).trans (y0 t v)
      map_add' := fun u v => by
        have := uniq (hy 0 (u + v)) (lin 1 1 (hy 0 u) (hy 0 v)) 0 (by simp only [y0, one_smul]) t
        simpa only [one_smul] using this
      map_smul' := fun z u => by
        have := uniq (hy 0 (z • u)) (lin z 0 (hy 0 u) (hy 0 u)) 0 (by simp only [y0, zero_smul, add_zero]) t
        simpa only [zero_smul, add_zero, RingHom.id_apply] using this
      norm_map' := fun u => (len (hy 0 u) t 0).trans (by rw [y0]) }
  have hY : ∀ u t, HasDerivAt (fun t => Y t u) (-h t (Y t u)) t := fun u t => hy 0 u t
  have Y0 : ∀ u, Y 0 u = u := fun u => y0 0 u
  let P : ℝ → S →ₗᵢ[ℂ] J := fun t => (V t).toLinearIsometry.comp (c.comp (Y t).toLinearIsometry)
  have hP : ∀ t u, P t u = V t (c (Y t u)) := fun _ _ => rfl
  let g : ℝ → S → S := fun t u => (Y t).symm (h t (Y t u))
  have hg : ∀ t u, Y t (g t u) = h t (Y t u) := fun t u => (Y t).apply_symm_apply _
  refine ⟨P, g, ⟨dense_univ, fun t u => ?_, fun t x hx => ?_, fun u _ => ⟨fun t => K t (Y t u) + V t (c (-h t (Y t u))), fun t => ?_, fun t => ?_, fun t => ?_⟩⟩, fun u => by rw [hP, Y0], fun t u v => ?_, fun t u => ?_, fun Ψ hΨ => ?_⟩
  · rw [hP, ask_apply, (V t).symm_apply_apply, p.yes]
  · obtain ⟨v, hv⟩ := p.onto ((V t).symm x) (by
      have := congrArg (V t).symm hx
      rwa [ask_apply, (V t).symm_apply_apply] at this)
    exact ⟨(Y t).symm v, by rw [hP, (Y t).apply_symm_apply, hv, (V t).apply_symm_apply]⟩
  · show ask F V t (P t u) = P t u
    rw [hP, ask_apply, (V t).symm_apply_apply, p.yes]
  · have a : HasDerivAt (fun s => c (Y s u)) (c (-h t (Y t u))) t := (c.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hY u t)
    exact product (V := fun s => (V s).toLinearIsometry) a (p.rate t (Y t u)) p.cont
  · rw [ask_apply, map_add, (V t).symm_apply_apply, map_add, p.yes, ← hh, map_neg, add_neg_cancel, map_zero]
  · rw [← (Y t).inner_map_map, hg, skew, ← hg, (Y t).inner_map_map]
  · refine ⟨K t (Y t u), ?_, ?_⟩
    · rw [hP, (V t).symm_apply_apply]; exact p.rate t _
    · rw [ask_apply, ← hh, hP, hg]
  · obtain ⟨u, hu⟩ := p.onto (F Ψ) (p.twice Ψ)
    have back : ∀ t, (V t).symm Ψ = Ψ := fun t => by conv_lhs => rw [← hΨ t, (V t).symm_apply_apply]
    refine ⟨fun t => (Y t).symm u, fun t => ?_, fun t => ?_⟩
    · rw [hP, (Y t).apply_symm_apply, hu, ask_apply, back]
    · set v := (Y t).symm u with hv
      have yv : Y t v = u := (Y t).apply_symm_apply u
      -- `Y s` backwards is continuous on each state, because `Y s` is.
      have cY : ∀ z, Continuous fun s => (Y s).symm z := fun z => by
        rw [continuous_iff_continuousAt]
        intro r
        rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
        have b := tendsto_iff_norm_sub_tendsto_zero.mp (hY ((Y r).symm z) r).continuousAt.tendsto
        simp only [(Y r).apply_symm_apply] at b
        refine b.congr fun s => ?_
        rw [← (Y s).norm_map ((Y s).symm z - (Y r).symm z), map_sub, (Y s).apply_symm_apply, norm_sub_rev]
      have a : HasDerivAt (fun s => u - Y s v) (h t u) t := by
        have := (hasDerivAt_const t u).sub (hY v t)
        rwa [yv, zero_sub, neg_neg] at this
      have b : HasDerivAt (fun s => (Y s).symm (u - Y s v)) (0 + (Y t).symm (h t u)) t :=
        product (V := fun s => (Y s).symm.toLinearIsometry) (y := 0) a (by simp only [yv, sub_self, map_zero]; exact hasDerivAt_const t (0 : S)) cY
      rw [zero_add] at b
      have e : g t v = (Y t).symm (h t u) := by show (Y t).symm (h t (Y t v)) = _; rw [yv]
      rw [e]
      refine (b.add_const v).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp only [map_sub, (Y s).symm_apply_apply, sub_add_cancel]

#print axioms energies
#print axioms slices
end Slices
