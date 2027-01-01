import Openlaw

/- **The law with an additional energy that has no bound exists, and there is only one.** The conditions are those of `Openlaw.Steps`. The solutions of `Openlaw` belong to states in which the number has a bound. Every state is a limit of such states, and so every state has a solution (`paths`). Together they form a law that does the same at every time and is continuous in time (`exists_law`). It is the only one (`one_law`), and every continuous path that obeys the equation is a path of this law (`only_path`). A state that obeys an equation without time, cut at every number, obeys it for the whole law (`from_law`). -/
namespace Openpaths
open scoped InnerProductSpace Topology
open ContinuousLinearMap MeasureTheory Filter Anyrest Openlaw
open OneTime (turn turn_norm)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {U : ℝ → V ≃ₗᵢ[ℂ] V} {P D : ℕ → V →L[ℂ] V} {g : ℝ}

theorem cut_cont (h : Steps U P D g) {z : ℝ → V} (zc : Continuous z) (L : ℕ) : Continuous fun s => run U (adjoint (D L)) s (z s) := Solve.along (seen_cont h.law _) zc

/-- The equation as an integral gives the equation as a derivative. -/
theorem pushed (h : Steps U P D g) {z : ℝ → V} (zc : Continuous z) (hz : Cut U P D z) : Pushed U P D z fun _ => 0 := fun L t => by
  have c := cut_cont h zc L
  have := (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t) c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).const_add (P L (z 0))
  rw [map_zero, add_zero]
  exact this.congr_of_eventuallyEq (Eventually.of_forall (hz L))

/-- The equation as a derivative gives the equation as an integral. -/
theorem summed (h : Steps U P D g) {z : ℝ → V} (zc : Continuous z) (hz : Pushed U P D z fun _ => 0) : Cut U P D z := fun L t => by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => by simpa only [map_zero, add_zero] using hz L s) ((cut_cont h zc L).intervalIntegrable _ _)
  rw [this, add_sub_cancel]

/-- Two solutions that begin with finitely many quanta keep their inner product. -/
theorem sols (h : Steps U P D g) {m m' : ℕ} {x y : V} (hx : P m x = x) (hy : P m' y = y) (t : ℝ) : ⟪sol U D m x t, sol U D m' y t⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [sol_keeps h hx (sol_cont h m' y) continuous_const (pushed h (sol_cont h m' y) (sol_cut h hy)) t, sol_start]
  simp

omit [CompleteSpace V] in
theorem far {a b x y : V} (aa : ⟪a, a⟫_ℂ = ⟪x, x⟫_ℂ) (ab : ⟪a, b⟫_ℂ = ⟪x, y⟫_ℂ) (bb : ⟪b, b⟫_ℂ = ⟪y, y⟫_ℂ) : ‖a - b‖ = ‖x - y‖ := by
  have ba : ⟪b, a⟫_ℂ = ⟪y, x⟫_ℂ := by rw [← inner_conj_symm, ab, inner_conj_symm]
  have k : ⟪a - b, a - b⟫_ℂ = ⟪x - y, x - y⟫_ℂ := by simp only [inner_sub_left, inner_sub_right, aa, ab, bb, ba]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at k
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast k)

/-- **From every state there is a path.** It obeys the equation for every cut, and it keeps its inner product with every other path that obeys the equation, up to the source. -/
theorem paths (h : Steps U P D g) (x : V) : ∃ y : ℝ → V, y 0 = x ∧ Continuous y ∧ Cut U P D y ∧
    ∀ z s : ℝ → V, Continuous z → Continuous s → Pushed U P D z s → ∀ t, ⟪y t, z t⟫_ℂ = ⟪x, z 0⟫_ℂ + ∫ r in (0 : ℝ)..t, ⟪y r, s r⟫_ℂ := by
  have inP : ∀ m, P m (P m x) = P m x := fun m => by rw [h.nest, min_self]
  set Y : ℕ → ℝ → V := fun m => sol U D m (P m x) with hY
  have dist : ∀ m m' t, ‖Y m t - Y m' t‖ = ‖P m x - P m' x‖ := fun m m' t => far (sols h (inP _) (inP _) t) (sols h (inP _) (inP _) t) (sols h (inP _) (inP _) t)
  have cau : ∀ t, CauchySeq fun m => Y m t := fun t => by
    have c := (h.full x).cauchySeq
    rw [Metric.cauchySeq_iff] at c ⊢
    intro ε ε0
    obtain ⟨N, hN⟩ := c ε ε0
    exact ⟨N, fun m hm m' hm' => by rw [dist_eq_norm, dist, ← dist_eq_norm]; exact hN m hm m' hm'⟩
  choose y hy using fun t => cauchySeq_tendsto_of_complete (cau t)
  have near : ∀ m t, ‖Y m t - y t‖ = ‖P m x - x‖ := fun m t => by
    have a : Tendsto (fun m' => ‖Y m t - Y m' t‖) atTop (𝓝 ‖Y m t - y t‖) := (tendsto_const_nhds.sub (hy t)).norm
    have b : Tendsto (fun m' => ‖P m x - P m' x‖) atTop (𝓝 ‖P m x - x‖) := (tendsto_const_nhds.sub (h.full x)).norm
    simp only [dist] at a
    exact tendsto_nhds_unique a b
  have len : ∀ m t, ‖Y m t‖ ≤ ‖x‖ := fun m t => by
    have k := sols h (inP m) (inP m) t
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at k
    have k' : ‖Y m t‖ = ‖P m x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast k)
    rw [k']
    exact h.short m x
  have gone : Tendsto (fun m => ‖P m x - x‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp (h.full x)
  have Yc : ∀ m, Continuous (Y m) := fun m => sol_cont h m _
  have yc : Continuous y := by
    refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
    obtain ⟨ε, ε0, hε⟩ := Metric.mem_uniformity_dist.mp hu
    obtain ⟨m, hm⟩ := (gone.eventually (gt_mem_nhds ε0)).exists
    exact ⟨Y m, Yc m, fun t => hε (by rw [dist_comm, dist_eq_norm, near]; exact hm)⟩
  have Y0 : ∀ m, Y m 0 = P m x := fun m => sol_start
  have y0 : y 0 = x := tendsto_nhds_unique (hy 0) (by simp only [Y0]; exact h.full x)
  refine ⟨y, y0, yc, fun L t => ?_, fun z s zc sc hz t => ?_⟩
  · have a : Tendsto (fun m => P L (Y m t)) atTop (𝓝 (P L (y t))) := ((P L).continuous.tendsto _).comp (hy t)
    have b : Tendsto (fun m => P L (Y m 0) + ∫ s in (0 : ℝ)..t, run U (adjoint (D L)) s (Y m s)) atTop (𝓝 (P L (y 0) + ∫ s in (0 : ℝ)..t, run U (adjoint (D L)) s (y s))) := by
      refine (((P L).continuous.tendsto _).comp (hy 0)).add (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ‖adjoint (D L)‖ * ‖x‖) (Eventually.of_forall fun m => (cut_cont h (Yc m) L).aestronglyMeasurable) (Eventually.of_forall fun m => Eventually.of_forall fun r _ => ?_) intervalIntegrable_const (Eventually.of_forall fun r _ => ((run U (adjoint (D L)) r).continuous.tendsto _).comp (hy r)))
      refine ((run U (adjoint (D L)) r).le_of_opNorm_le (c := ‖adjoint (D L)‖) ?_ _).trans (mul_le_mul_of_nonneg_left (len m r) (norm_nonneg _))
      rw [ContinuousLinearMap.norm_restrictScalars]
      exact seen_norm _ _ _
    exact tendsto_nhds_unique (a.congr fun m => sol_cut h (inP m) L t) b
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := -|t|) (b := |t|)).exists_bound_of_continuousOn sc.continuousOn
    have a : Tendsto (fun m => ⟪Y m t, z t⟫_ℂ) atTop (𝓝 ⟪y t, z t⟫_ℂ) := (hy t).inner tendsto_const_nhds
    have b : Tendsto (fun m => ⟪P m x, z 0⟫_ℂ + ∫ r in (0 : ℝ)..t, ⟪Y m r, s r⟫_ℂ) atTop (𝓝 (⟪x, z 0⟫_ℂ + ∫ r in (0 : ℝ)..t, ⟪y r, s r⟫_ℂ)) :=
      ((h.full x).inner tendsto_const_nhds).add (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ‖x‖ * C) (Eventually.of_forall fun m => ((Yc m).inner sc).aestronglyMeasurable) (Eventually.of_forall fun m => Eventually.of_forall fun r hr => (norm_inner_le_norm _ _).trans (mul_le_mul (len m r) (hC r (abs_le.mp (within hr))) (norm_nonneg _) (norm_nonneg _))) intervalIntegrable_const (Eventually.of_forall fun r _ => (hy r).inner tendsto_const_nhds))
    exact tendsto_nhds_unique (a.congr fun m => sol_keeps h (inP m) zc sc hz t) b

/-- **A law with the additional energy of all steps together.** It does the same at every time, it is continuous in time, and every state obeys Schrödinger's equation, cut at every number. -/
structure Obeys (U : ℝ → V ≃ₗᵢ[ℂ] V) (P D : ℕ → V →L[ℂ] V) (M : ℝ → V ≃ₗᵢ[ℂ] V) : Prop where
  goes : Goes M
  moves : ∀ x, Cut U P D fun t => (U t).symm (M t x)

theorem along_law {M : ℝ → V ≃ₗᵢ[ℂ] V} (law : Goes M) {y : ℝ → V} (hy : Continuous y) : Continuous fun t => M t (y t) :=
  Solve.along (A := fun t => ((M t).toContinuousLinearEquiv : V →L[ℂ] V).restrictScalars ℝ) law.cont hy

theorem along_back {M : ℝ → V ≃ₗᵢ[ℂ] V} (law : Goes M) {y : ℝ → V} (hy : Continuous y) : Continuous fun t => (M t).symm (y t) :=
  Solve.along (A := fun t => ((M t).symm.toContinuousLinearEquiv : V →L[ℂ] V).restrictScalars ℝ) (Lawstands.back_cont law.cont) hy

/-- The law exists, and its paths keep their inner products with all other paths, up to the source. -/
theorem law_keeps (h : Steps U P D g) : ∃ M, Obeys U P D M ∧
    ∀ x (z s : ℝ → V), Continuous z → Continuous s → Pushed U P D z s → ∀ t, ⟪(U t).symm (M t x), z t⟫_ℂ = ⟪x, z 0⟫_ℂ + ∫ r in (0 : ℝ)..t, ⟪(U r).symm (M r x), s r⟫_ℂ := by
  choose y y0 yc cut keeps using paths h
  have both : ∀ x x' t, ⟪y x t, y x' t⟫_ℂ = ⟪x, x'⟫_ℂ := fun x x' t => by
    rw [keeps x (y x') (fun _ => 0) (yc x') continuous_const (pushed h (yc x') (cut x')) t, y0]
    simp
  have nul : ∀ {w : V}, ⟪w, w⟫_ℂ = 0 → w = 0 := fun e => inner_self_eq_zero.mp e
  let Z : ℝ → V →ₗᵢ[ℂ] V := fun t =>
    { toFun := fun x => y x t
      map_add' := fun a b => by
        refine sub_eq_zero.mp (nul ?_)
        simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, both]
        ring
      map_smul' := fun c a => by
        refine sub_eq_zero.mp (nul ?_)
        simp only [RingHom.id_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, both]
        ring
      norm_map' := fun x => by
        have k := both x x t
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at k
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast k) }
  have Z_at : ∀ t x, Z t x = y x t := fun _ _ => rfl
  have back : ∀ t b v, (U t).symm (U (t + b) v) = U b v := fun t b v => by rw [h.law.group, LinearIsometryEquiv.symm_apply_apply]
  -- waiting does not change the law
  have wait : ∀ t b x x', ⟪U t (Z t x), U (t + b) (Z (t + b) x')⟫_ℂ = ⟪x, U b (Z b x')⟫_ℂ := fun t b x x' => by
    have c : Continuous fun t => U b (y x' (t + b)) := (U b).continuous.comp ((yc x').comp (continuous_id.add continuous_const))
    have p : Pushed U P D (fun t => U b (y x' (t + b))) fun _ => 0 := fun L t => by
      have d := ((((U b).toContinuousLinearEquiv : V →L[ℂ] V).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t ((pushed h (yc x') (cut x') L (t + b)).comp_add_const t b))
      have e : (fun t => P L (U b (y x' (t + b)))) = fun t => U b (P L (y x' (t + b))) := funext fun t => h.calm _ _ _
      rw [e]
      refine d.congr_deriv ?_
      rw [map_zero, add_zero, add_zero]
      show U b (-Complex.I • (U (t + b)).symm (adjoint (D L) (U (t + b) (y x' (t + b))))) = -Complex.I • (U t).symm (adjoint (D L) (U t (U b (y x' (t + b)))))
      rw [map_smul, ← h.law.group]
      congr 1
      apply (U t).injective
      rw [LinearIsometryEquiv.apply_symm_apply, ← h.law.group, LinearIsometryEquiv.apply_symm_apply]
    have k := keeps x _ _ c continuous_const p t
    simp only [inner_zero_right, intervalIntegral.integral_zero, add_zero, zero_add] at k
    rw [← LinearIsometryEquiv.inner_map_map (U t).symm, LinearIsometryEquiv.symm_apply_apply, back]
    exact k
  have zero : ∀ x, U 0 (Z 0 x) = x := fun x => by rw [h.law.start, Z_at, y0]
  have onto : ∀ t, Function.Surjective ((U t).toLinearIsometry.comp (Z t)) := fun t x' => by
    refine ⟨U (-t) (Z (-t) x'), ?_⟩
    have a := wait t (-t) (U (-t) (Z (-t) x')) x'
    rw [add_neg_cancel, zero, LinearIsometryEquiv.inner_map_map, LinearIsometry.inner_map_map] at a
    have b : ⟪x', U t (Z t (U (-t) (Z (-t) x')))⟫_ℂ = ⟪x', x'⟫_ℂ := by rw [← inner_conj_symm, a, inner_conj_symm]
    refine sub_eq_zero.mp (nul ?_)
    show ⟪U t (Z t (U (-t) (Z (-t) x'))) - x', U t (Z t (U (-t) (Z (-t) x'))) - x'⟫_ℂ = 0
    simp only [inner_sub_left, inner_sub_right, a, b, LinearIsometryEquiv.inner_map_map, LinearIsometry.inner_map_map]
    ring
  let M : ℝ → V ≃ₗᵢ[ℂ] V := fun t => LinearIsometryEquiv.ofSurjective ((U t).toLinearIsometry.comp (Z t)) (onto t)
  have M_at : ∀ t x, M t x = U t (Z t x) := fun _ _ => rfl
  have e : ∀ x t, (U t).symm (M t x) = y x t := fun x t => (U t).symm_apply_apply _
  refine ⟨M, ⟨⟨zero, fun s t x => ?_, fun x => along_law h.law (yc x)⟩, fun x => ?_⟩, fun x => by simp only [e]; exact keeps x⟩
  · refine ext_inner_left ℂ fun w => ?_
    obtain ⟨v, rfl⟩ := (M s).surjective w
    rw [LinearIsometryEquiv.inner_map_map]
    exact wait s t v x
  · simp only [e]
    exact cut x

omit [CompleteSpace V] in
theorem back_start {M : ℝ → V ≃ₗᵢ[ℂ] V} (law : Goes M) (v : V) : (M 0).symm v = v := (M 0).injective (by rw [LinearIsometryEquiv.apply_symm_apply, law.start])

/-- **The law exists.** -/
theorem exists_law (h : Steps U P D g) : ∃ M, Obeys U P D M := (law_keeps h).imp fun _ k => k.1

/-- There is one law whose paths are all paths that obey the equation. -/
theorem all_paths (h : Steps U P D g) : ∃ M, Obeys U P D M ∧ ∀ z : ℝ → V, Continuous z → Cut U P D z → ∀ t, U t (z t) = M t (z 0) := by
  obtain ⟨M, hM, keeps⟩ := law_keeps h
  refine ⟨M, hM, fun z zc hz t => ext_inner_left ℂ fun w => ?_⟩
  obtain ⟨v, rfl⟩ := (M t).surjective w
  have k := keeps v z (fun _ => 0) zc continuous_const (pushed h zc hz) t
  simp only [inner_zero_right, intervalIntegral.integral_zero, add_zero] at k
  rw [LinearIsometryEquiv.inner_map_map, ← k, ← LinearIsometryEquiv.inner_map_map (U t) ((U t).symm _), LinearIsometryEquiv.apply_symm_apply]

theorem path_cont (law : Goes U) {M : ℝ → V ≃ₗᵢ[ℂ] V} (hM : Obeys U P D M) (x : V) : Continuous fun t => (U t).symm (M t x) := along_back law (hM.goes.cont x)

/-- **There is only one such law.** -/
theorem one_law (h : Steps U P D g) {M M' : ℝ → V ≃ₗᵢ[ℂ] V} (hM : Obeys U P D M) (hM' : Obeys U P D M') : M = M' := by
  obtain ⟨N, -, all⟩ := all_paths h
  have e : ∀ {M : ℝ → V ≃ₗᵢ[ℂ] V}, Obeys U P D M → ∀ t x, M t x = N t x := fun {M} hM t x => by
    have k := all _ (path_cont h.law hM x) (hM.moves x) t
    rwa [LinearIsometryEquiv.apply_symm_apply, hM.goes.start, ← h.law.start ((U 0).symm x), LinearIsometryEquiv.apply_symm_apply] at k
  exact funext fun t => LinearIsometryEquiv.ext fun x => (e hM t x).trans (e hM' t x).symm

/-- **Every path that obeys the equation is a path of the law.** Nothing but continuity is asked of the path. -/
theorem only_path (h : Steps U P D g) {M : ℝ → V ≃ₗᵢ[ℂ] V} (hM : Obeys U P D M) {z : ℝ → V} (zc : Continuous z) (hz : Cut U P D z) (t : ℝ) : U t (z t) = M t (z 0) := by
  obtain ⟨N, hN, all⟩ := all_paths h
  rw [one_law h hM hN]
  exact all z zc hz t

/-- **An equation without time, seen from the law.** The state `χ` and the source `η` are given. If the state obeys the equation with the source for every cut, seen from the law `U` without the additional energy, then it obeys the full equation, seen from the law `M` with the additional energy. In this way the state is found to be in the domain of the energy behind `M`. -/
theorem from_law (h : Steps U P D g) {M : ℝ → V ≃ₗᵢ[ℂ] V} (hM : Obeys U P D M) {q : ℝ} {χ η : V}
    (rule : ∀ (L : ℕ) (t : ℝ), HasDerivAt (fun t => turn (q * t) • (U t).symm (P L χ)) (-Complex.I • turn (q * t) • (U t).symm (adjoint (D L) χ + P L η)) t) (t : ℝ) :
    HasDerivAt (fun t => turn (q * t) • (M t).symm χ) (-Complex.I • turn (q * t) • (M t).symm η) t := by
  obtain ⟨N, hN, keeps⟩ := law_keeps h
  obtain rfl := one_law h hM hN
  have tc := Lawstands.turn_cont q
  set z : ℝ → V := fun t => turn (q * t) • (U t).symm χ with hz
  set s : ℝ → V := fun t => -Complex.I • turn (q * t) • (U t).symm η with hs
  have zc : Continuous z := tc.smul (Lawstands.back_cont h.law.cont χ)
  have sc : Continuous s := (tc.smul (Lawstands.back_cont h.law.cont η)).const_smul _
  have p : Pushed U P D z s := fun L t => by
    have e : (fun t => P L (z t)) = fun t => turn (q * t) • (U t).symm (P L χ) := funext fun t => by rw [hz]; dsimp only; rw [map_smul, calm' h]
    rw [e]
    refine (rule L t).congr_deriv ?_
    show _ = -Complex.I • (U t).symm (adjoint (D L) (U t (turn (q * t) • (U t).symm χ))) + P L (-Complex.I • turn (q * t) • (U t).symm η)
    rw [map_smul, map_smul, map_smul, map_smul, map_smul, calm' h, LinearIsometryEquiv.apply_symm_apply, map_add, smul_add, smul_add]
  set w' : ℝ → V := fun t => -Complex.I • turn (q * t) • (M t).symm η with hw'
  have wc : Continuous w' := (tc.smul (Lawstands.back_cont hM.goes.cont η)).const_smul _
  have turned : ∀ t (x v : V), ⟪(U t).symm (M t x), (U t).symm v⟫_ℂ = ⟪x, (M t).symm v⟫_ℂ := fun t x v => by
    rw [LinearIsometryEquiv.inner_map_map, ← LinearIsometryEquiv.inner_map_map (M t) x, LinearIsometryEquiv.apply_symm_apply]
  have eq : ∀ t, turn (q * t) • (M t).symm χ = turn (q * 0) • (M 0).symm χ + ∫ r in (0 : ℝ)..t, w' r := fun t => by
    refine ext_inner_left ℂ fun x => ?_
    have k := keeps x z s zc sc p t
    have i : ⟪x, ∫ r in (0 : ℝ)..t, w' r⟫_ℂ = ∫ r in (0 : ℝ)..t, ⟪x, w' r⟫_ℂ := ((innerSL ℂ x).intervalIntegral_comp_comm (wc.intervalIntegrable 0 t)).symm
    have a : ⟪x, z 0⟫_ℂ = ⟪x, turn (q * 0) • (M 0).symm χ⟫_ℂ := by
      rw [hz]
      dsimp only
      rw [back_start h.law, back_start hM.goes]
    have b : ∀ r, ⟪(U r).symm (M r x), s r⟫_ℂ = ⟪x, w' r⟫_ℂ := fun r => by
      rw [hs, hw']
      dsimp only
      rw [inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, turned]
    rw [inner_add_right, i, ← a, ← funext b, ← k, hz]
    dsimp only
    rw [inner_smul_right, inner_smul_right, turned]
  have d := (intervalIntegral.integral_hasDerivAt_right (wc.intervalIntegrable 0 t) wc.stronglyMeasurable.stronglyMeasurableAtFilter wc.continuousAt).const_add (turn (q * 0) • (M 0).symm χ)
  exact d.congr_of_eventuallyEq (Eventually.of_forall eq)

#print axioms cut_cont
#print axioms pushed
#print axioms summed
#print axioms sols
#print axioms far
#print axioms paths
#print axioms along_law
#print axioms along_back
#print axioms law_keeps
#print axioms back_start
#print axioms exists_law
#print axioms all_paths
#print axioms path_cont
#print axioms one_law
#print axioms only_path
#print axioms from_law
end Openpaths
