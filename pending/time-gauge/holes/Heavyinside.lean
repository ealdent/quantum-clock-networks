import Dustroad
import Heavystates

/- **An inside that is filled with matter at rest: in every state without time each wave carries a body at rest along the proper time of relativity.**

The inside of a black hole is filled evenly with matter at rest. Its energy is `κ μ / a` in the pace in which the sphere shrinks evenly, where `a` is the stretch along the tube (`dust`). `μ` can have any value that leaves room for the black hole, `μ ^ 2 r < c₀`. So the matter changes the path of the black hole. In the matter there is a body with the inner energy `H` (`rest`), for example an atom or a clock.

`Dustroad` has the path of this black hole in the theory of relativity, in closed form, and the proper time along it. The state of the body at the sizes `s` and `c` is the one that it reaches by itself in the proper time since the sphere had its largest size (`told`). Without matter this moment is the horizon. With matter there is no horizon, and the space is the one of Kantowski and Sachs with dust.

**What is proved.**
* In every solution of the equation without time, with any values on the edges, the part that lies along one wave and this story is the same at every size of the sphere, up to an error that is small like `1 / κ` (`every_heavy`).
* For every large `κ` there is a solution that contains the whole story: at every size of the sphere the amplitude is the whole weight of the story, up to `D / κ` (`full`). The weight is the one over the masses of the black hole and does not depend on `κ` (`weight`).

So the proper time of relativity orders the states of the body also where the matter itself bends the space, and not only for a light body in a given space. `Mixeddust` has the same for every question about the body, if the state is a sum of quick waves.

What this does not show. In `every_heavy` the wave and the story belong to the question. The energies `κ μ / a` and `H / a` are taken from the theory of relativity. The matter is at rest and even along the tube, without pressure. There are no waves of gravity and no rotation. The sphere stays larger than zero, and the sizes stay away from the moment when the sphere is largest. The story must stay away from the edges. The body does not act on the matter except through the two sizes of space. -/
namespace Heavyinside
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Heavyroad Dustroad Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The energy of matter at rest as a part of `κ`, in the pace in which the sphere shrinks evenly. -/
noncomputable def dust (μ r s c : ℝ) : ℝ := μ * √((r - s) / c)

/-- The energy of a body at rest with the inner energy `H`, in the same pace. -/
noncomputable def rest (r : ℝ) (H : W →L[ℂ] W) (s c : ℝ) : W →L[ℂ] W := √((r - s) / c) • H

/-- **The story of the body.** At the sizes `s` and `c` the body is in the state that it reaches by itself, by the law `U`, in the proper time since the sphere had its largest size. `ξ n` is its state at that moment, for the mass `n`. The factor `thick` belongs to the spreading of the paths. -/
noncomputable def told (μ q r : ℝ) (U : ℝ → W →L[ℂ] W) (ξ : ℝ → W) (s c : ℝ) : W := thick μ q r s c • U (since μ q r s c) (ξ (mass μ q r s c))

section sizes
variable {μ q r T c₀ s c : ℝ}

theorem massS_neg (μ0 : 0 ≤ μ) (q0 : 0 < q) (w : Within μ r s c) : massS μ q r s c ≤ 0 := by
  have t0 := (speed_spec μ0 q0 w).1
  have p0 : 0 < phaseC μ q r s c := div_pos t0 (stretch_pos w)
  have p1 : 0 < phaseS μ q r s c := div_pos (sub_pos.mpr w.2.2) t0
  have k := mass_along μ0 q0 w
  rw [massC_eq μ0 q0 w] at k
  have : 0 ≤ phaseS μ q r s c * (phaseC μ q r s c * thick μ q r s c ^ 2) := by positivity
  by_contra h
  have := mul_pos p0 (not_le.mp h)
  linarith

/-- At a fixed `c` the mass falls while the sphere shrinks. -/
theorem mass_falls (μ0 : 0 ≤ μ) (q0 : 0 < q) (c0 : 0 < c₀) (Tr : T < r) (small : μ ^ 2 * r < c₀) (hc : c₀ ≤ c) : AntitoneOn (fun s => mass μ q r s c) (Icc 0 T) := by
  have w : ∀ s ∈ Icc 0 T, Within μ r s c := fun s hs => within_of μ0 c0 Tr small hs hc
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun s hs => (mass_s μ0 q0 (w s hs)).continuousAt.continuousWithinAt) (fun s hs => ?_) fun s hs => ?_
  · exact (mass_s μ0 q0 (w s (interior_subset hs))).differentiableAt.differentiableWithinAt
  · rw [(mass_s μ0 q0 (w s (interior_subset hs))).deriv]
    exact massS_neg μ0 q0 (w s (interior_subset hs))

theorem root_slope (b0 : 0 < r - s) (c0 : 0 < c) : HasDerivAt (fun c => √((r - s) / c)) (-((r - s) / c ^ 2) / (2 * √((r - s) / c))) c := by
  have d := ((hasDerivAt_inv c0.ne').const_mul (r - s)).sqrt (x := c) (by positivity)
  simp only [← div_eq_mul_inv] at d
  refine d.congr_deriv ?_
  congr 1
  ring

theorem root_cont {c₁ : ℝ} (c0 : 0 < c₀) : ContinuousOn (fun p : ℝ × ℝ => √((r - p.1) / p.2)) (Icc 0 T ×ˢ Icc c₀ c₁) :=
  Real.continuous_sqrt.comp_continuousOn ((continuousOn_const.sub continuousOn_fst).div continuousOn_snd fun _ hp => (c0.trans_le hp.2.1).ne')

theorem root_cont' {c₁ : ℝ} (c0 : 0 < c₀) (Tr : T < r) : ContinuousOn (fun p : ℝ × ℝ => -((r - p.1) / p.2 ^ 2) / (2 * √((r - p.1) / p.2))) (Icc 0 T ×ˢ Icc c₀ c₁) := by
  refine ((continuousOn_const.sub continuousOn_fst).div (continuousOn_snd.pow 2) fun p hp => pow_ne_zero 2 (c0.trans_le hp.2.1).ne').neg.div (continuousOn_const.mul (root_cont c0)) fun p hp => ?_
  have b : 0 < r - p.1 := sub_pos.mpr (hp.1.2.trans_lt Tr)
  have c := c0.trans_le hp.2.1
  positivity

/-- The matter is not heavier than the black hole allows. -/
theorem room (μ0 : 0 ≤ μ) (c0 : 0 < c₀) (Tr : T < r) (small : μ ^ 2 * r < c₀) : 0 < 1 - μ * √(r / c₀) ∧ ∀ s ∈ Icc 0 T, ∀ c, c₀ ≤ c → dust μ r s c ≤ 1 - (1 - μ * √(r / c₀)) := by
  refine ⟨?_, fun s hs c hc => ?_⟩
  · have : μ * √(r / c₀) < 1 := by
      rw [← Real.sqrt_sq μ0, ← Real.sqrt_mul (sq_nonneg μ), Real.sqrt_lt' one_pos, one_pow, ← mul_div_assoc, div_lt_one c0]
      exact small
    linarith
  · rw [sub_sub_cancel, dust]
    have r0 : 0 ≤ r - s := by linarith [hs.2]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div₀ (by linarith [hs.1]) (by linarith [hs.1]) c0 hc)) μ0

end sizes

variable [CompleteSpace W] {μ q r T c₀ c₁ n₀ n₁ : ℝ} {H : W →L[ℂ] W} {U : ℝ → W →L[ℂ] W} {ξ ξ₁ ξ₂ : ℝ → W}

theorem rest_self (hH : adjoint H = H) (r s c : ℝ) : adjoint (rest r H s c) = rest r H s c := by
  rw [rest, ← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, hH]

omit [CompleteSpace W] in
/-- The story stays away from the two edges. -/
theorem edges (μ0 : 0 ≤ μ) (q0 : 0 < q) (c0 : 0 < c₀) (c01 : c₀ ≤ c₁) (Tr : T < r) (small : μ ^ 2 * r < c₀) (d : ∀ n, HasDerivAt ξ (ξ₁ n) n)
    (near : mass μ q r 0 c₀ < n₀) (far : n₁ < mass μ q r T c₁) (low : ∀ n ≤ n₀, ξ n = 0) (high : ∀ n, n₁ ≤ n → ξ n = 0) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (ξ (mass μ q r s c₀) = 0 ∧ ξ₁ (mass μ q r s c₀) = 0) ∧ ξ (mass μ q r s c₁) = 0 ∧ ξ₁ (mass μ q r s c₁) = 0 := by
  have T0 := hs.1.trans hs.2
  have a : mass μ q r s c₀ < n₀ := (mass_falls μ0 q0 c0 Tr small le_rfl (left_mem_Icc.mpr T0) hs hs.1).trans_lt near
  have b : n₁ < mass μ q r s c₁ := far.trans_le (mass_falls μ0 q0 c0 Tr small c01 hs (right_mem_Icc.mpr T0) hs.2)
  have z : ∀ {n : ℝ}, ξ =ᶠ[𝓝 n] (fun _ => 0) → ξ₁ n = 0 := fun h => (d _).unique ((hasDerivAt_const _ (0 : W)).congr_of_eventuallyEq h)
  exact ⟨⟨low _ a.le, z (Filter.mem_of_superset (Iio_mem_nhds a) fun n h => low n (le_of_lt h))⟩, high _ b.le, z (Filter.mem_of_superset (Ioi_mem_nhds b) fun n h => high n (le_of_lt h))⟩

/-- **In every state without time each wave carries a body at rest along the proper time of relativity, in a black hole that is filled with matter.** The matter is at rest and has the energy `κ μ / a`, which may be as large as the energy of the black hole allows. It changes the path of the black hole, and the story follows the changed path. In every solution of the equation without time the part that lies along one wave and this story is the same at every size of the sphere, up to an error that is small like `1 / κ`. -/
theorem every_heavy (hH : adjoint H = H) (Ut : ∀ t, HasDerivAt U (-(Complex.I • (H ∘L U t))) t) (μ0 : 0 ≤ μ) (q0 : 0 < q) (c0 : 0 < c₀) (c01 : c₀ ≤ c₁) (T0 : 0 ≤ T) (Tr : T < r) (small : μ ^ 2 * r < c₀)
    (ξc : Continuous ξ₂) (d : ∀ n, HasDerivAt ξ (ξ₁ n) n) (d₁ : ∀ n, HasDerivAt ξ₁ (ξ₂ n) n)
    (near : mass μ q r 0 c₀ < n₀) (far : n₁ < mass μ q r T c₁) (low : ∀ n ≤ n₀, ξ n = 0) (high : ∀ n, n₁ ≤ n → ξ n = 0) :
    Stays (dust μ r) (rest r H) T c₀ c₁ (phase μ q r) (phaseC μ q r) (told μ q r U ξ) := by
  obtain ⟨σsc, χs, χc, χsc, o, z, -⟩ := ride (T := T) (c₁ := c₁) μ0 q0 c0 Tr small Ut ξc d d₁
  have e := fun s (hs : s ∈ Icc 0 T) => edges μ0 q0 c0 c01 Tr small d near far low high hs
  have v : ∀ s c, ξ (mass μ q r s c) = 0 → told μ q r U ξ s c = 0 := fun s c h => by rw [told, h, map_zero, smul_zero]
  exact stays T0 c01 o (continuousOn_const.mul (root_cont c0)) ((root_cont c0).smul continuousOn_const) (fun s _ c _ => rest_self hH r s c)
    (fun s hs => ⟨v s c₀ (e s hs).1.1, z s c₀ (e s hs).1.1 (e s hs).1.2⟩) fun s hs => ⟨v s c₁ (e s hs).2.1, z s c₁ (e s hs).2.1 (e s hs).2.2⟩

omit [CompleteSpace W] in
/-- **The weight of the story is the weight over the masses.** It is the same number for every `κ`, and the sizes of space do not appear in it. -/
theorem weight (keeps : ∀ t x, ‖U t x‖ = ‖x‖) (κ : ℝ) (μ0 : 0 ≤ μ) (q0 : 0 < q) (c0 : 0 < c₀) (c01 : c₀ ≤ c₁) (Tr : T < r) (small : μ ^ 2 * r < c₀) (ξ0 : Continuous ξ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∫ c in c₀..c₁, (phaseC μ q r s c : ℂ) * ⟪Heavyroad.wave κ (phase μ q r) (told μ q r U ξ) s c, Heavyroad.wave κ (phase μ q r) (told μ q r U ξ) s c⟫_ℂ = ((∫ n in mass μ q r s c₀..mass μ q r s c₁, ‖ξ n‖ ^ 2 : ℝ) : ℂ) := by
  have w : ∀ c ∈ Icc c₀ c₁, Within μ r s c := fun c hc => within_of μ0 c0 Tr small hs hc.1
  have sq : Continuous fun n => ‖ξ n‖ ^ 2 := ξ0.norm.pow 2
  have dm : ∀ c ∈ uIcc c₀ c₁, HasDerivAt (mass μ q r s) (phaseC μ q r s c * thick μ q r s c ^ 2) c := fun c hc => by
    rw [uIcc_of_le c01] at hc
    exact (mass_c μ0 q0 (w c hc)).congr_deriv (massC_eq μ0 q0 (w c hc))
  have w' : ∀ p ∈ ({s} : Set ℝ) ×ˢ Icc c₀ c₁, Within μ r p.1 p.2 := fun p hp => by
    rw [show p.1 = s from hp.1]
    exact w p.2 hp.2
  obtain ⟨⟨-, -, kc, -⟩, ⟨m, -⟩, -, A, -⟩ := all_cont (q := q) μ0 q0 w'
  have i : ContinuousOn (fun c : ℝ => (s, c)) (Icc c₀ c₁) := (Continuous.prodMk_right s).continuousOn
  have j : MapsTo (fun c : ℝ => (s, c)) (Icc c₀ c₁) (({s} : Set ℝ) ×ˢ Icc c₀ c₁) := fun c hc => ⟨rfl, hc⟩
  have co : ContinuousOn (fun c => ‖ξ (mass μ q r s c)‖ ^ 2 * (phaseC μ q r s c * thick μ q r s c ^ 2)) (uIcc c₀ c₁) := by
    rw [uIcc_of_le c01]
    exact (sq.comp_continuousOn (m.comp i j)).mul ((kc.comp i j).mul ((A.comp i j).pow 2))
  have e : ∀ c ∈ uIcc c₀ c₁, (phaseC μ q r s c : ℂ) * ⟪Heavyroad.wave κ (phase μ q r) (told μ q r U ξ) s c, Heavyroad.wave κ (phase μ q r) (told μ q r U ξ) s c⟫_ℂ = ((‖ξ (mass μ q r s c)‖ ^ 2 * (phaseC μ q r s c * thick μ q r s c ^ 2) : ℝ) : ℂ) := fun c _ => by
    have n : ‖Heavyroad.wave κ (phase μ q r) (told μ q r U ξ) s c‖ ^ 2 = thick μ q r s c ^ 2 * ‖ξ (mass μ q r s c)‖ ^ 2 := by
      rw [Heavyroad.wave, norm_smul, turn_norm, one_mul, told, norm_smul, keeps, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [inner_self_eq_norm_sq_to_K]
    have n' : ((‖Heavyroad.wave κ (phase μ q r) (told μ q r U ξ) s c‖ : ℂ)) ^ 2 = ((thick μ q r s c ^ 2 * ‖ξ (mass μ q r s c)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← n]
      push_cast
      rfl
    show (phaseC μ q r s c : ℂ) * ((‖Heavyroad.wave κ (phase μ q r) (told μ q r U ξ) s c‖ : ℂ)) ^ 2 = _
    rw [n']
    push_cast
    ring
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_ofReal]
  congr 1
  have f : ∀ c ∈ uIcc c₀ c₁, HasDerivAt (fun c => ∫ n in mass μ q r s c₀..mass μ q r s c, ‖ξ n‖ ^ 2) (‖ξ (mass μ q r s c)‖ ^ 2 * (phaseC μ q r s c * thick μ q r s c ^ 2)) c := fun c hc =>
    HasDerivAt.comp c (h₂ := fun u => ∫ n in mass μ q r s c₀..u, ‖ξ n‖ ^ 2) (intervalIntegral.integral_hasDerivAt_right (sq.intervalIntegrable _ _) sq.stronglyMeasurable.stronglyMeasurableAtFilter sq.continuousAt) (dm c hc)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt f co.intervalIntegrable, intervalIntegral.integral_same, sub_zero]

/-- **There are states without time that contain the whole story, at every size of the sphere.** The black hole is filled with matter as in `every_heavy`. For every large `κ` there is a solution of the equation without time that is the wave of the story, up to an error with the mean square `C / κ ^ 2`. At every size `t` of the sphere the amplitude to find the story in it is the whole weight of the story, up to `D / κ`. So at every size the content is in the state that the body reaches in the proper time of relativity. -/
theorem full (hH : adjoint H = H) (U0 : U 0 = ContinuousLinearMap.id ℂ W) (Ut : ∀ t, HasDerivAt U (-(Complex.I • (H ∘L U t))) t) (μ0 : 0 ≤ μ) (q0 : 0 < q) (c0 : 0 < c₀) (c01 : c₀ ≤ c₁) (T0 : 0 < T) (Tr : T < r) (small : μ ^ 2 * r < c₀)
    (ξc : Continuous ξ₂) (d : ∀ n, HasDerivAt ξ (ξ₁ n) n) (d₁ : ∀ n, HasDerivAt ξ₁ (ξ₂ n) n)
    (near : mass μ q r 0 c₀ < n₀) (far : n₁ < mass μ q r T c₁) (low : ∀ n ≤ n₀, ξ n = 0) (high : ∀ n, n₁ ≤ n → ξ n = 0) :
    ∃ C D κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ, κ₀ ≤ κ → ∃ Ψ G : ℝ → ℝ → W, Timeless κ (total κ (dust μ r) (rest r H)) T c₀ c₁ Ψ G ∧
      ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖hold T c₀ c₁ (fun s c => Ψ s c - Heavyroad.wave κ (phase μ q r) (told μ q r U ξ) s c) s c‖ ^ 2 ≤ C / κ ^ 2 ∧
      ∀ t ∈ Icc 0 T, ‖seen κ c₀ c₁ (phase μ q r) (phaseC μ q r) (told μ q r U ξ) Ψ t - ((∫ n in mass μ q r 0 c₀..mass μ q r 0 c₁, ‖ξ n‖ ^ 2 : ℝ) : ℂ)‖ ≤ D / κ := by
  obtain ⟨D, D0, all⟩ := every_heavy hH Ut μ0 q0 c0 c01 T0.le Tr small ξc d d₁ near far low high
  obtain ⟨σsc, χs, χc, χsc, o, -, -⟩ := ride (T := T) (c₁ := c₁) μ0 q0 c0 Tr small Ut ξc d d₁
  have rm := room μ0 c0 Tr small
  have pos : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, 0 < r - s ∧ 0 < c := fun s hs c hc => ⟨by linarith [hs.2], c0.trans hc.1⟩
  obtain ⟨C, B, κ₀, κp, h⟩ := Heavystates.there_are (e := dust μ r) (e' := fun s c => μ * (-((r - s) / c ^ 2) / (2 * √((r - s) / c)))) (h := rest r H) (h' := fun s c => (-((r - s) / c ^ 2) / (2 * √((r - s) / c))) • H)
    T0 c01 rm.1 o (continuousOn_const.mul (root_cont c0)) (continuousOn_const.mul (root_cont' c0 Tr)) ((root_cont c0).smul continuousOn_const) ((root_cont' c0 Tr).smul continuousOn_const)
    (fun s hs c hc => (root_slope (pos s hs c hc).1 (pos s hs c hc).2).const_mul μ) (fun s hs c hc => (root_slope (pos s hs c hc).1 (pos s hs c hc).2).smul_const H)
    (fun s _ c _ => rest_self hH r s c) fun s hs c hc => rm.2 s hs c hc.1
  refine ⟨C, D * B, κ₀, κp, fun κ hκ => ?_⟩
  obtain ⟨Ψ, G, so, start, bound, near⟩ := h κ hκ
  refine ⟨Ψ, G, so, near, fun t ht => ?_⟩
  have l₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr T0.le
  have c1 : Continuous ξ := continuous_iff_continuousAt.2 fun t => (d t).continuousAt
  have w : seen κ c₀ c₁ (phase μ q r) (phaseC μ q r) (told μ q r U ξ) Ψ 0 = ((∫ n in mass μ q r 0 c₀..mass μ q r 0 c₁, ‖ξ n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← weight (life_keeps hH U0 Ut) κ μ0 q0 c0 c01 Tr small c1 l₀]
    refine intervalIntegral.integral_congr fun c hc => ?_
    rw [uIcc_of_le c01] at hc
    have e : Ψ 0 c = Heavyroad.wave κ (phase μ q r) (told μ q r U ξ) 0 c := start c hc
    simp only [e]
  rw [← w]
  exact all κ (κp.trans_le hκ) Ψ G so B bound t ht

#print axioms massS_neg
#print axioms mass_falls
#print axioms root_slope
#print axioms root_cont
#print axioms root_cont'
#print axioms room
#print axioms rest_self
#print axioms edges
#print axioms every_heavy
#print axioms weight
#print axioms full
end Heavyinside
