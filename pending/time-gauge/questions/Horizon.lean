import Everywhere
import Drift
import Mathlib.Analysis.Normed.Operator.Completeness

/- The time of those who stay outside a horizon. In special relativity a change of speed (a boost) stretches the shifts along a ray of light. For someone with a constant acceleration, who has a horizon behind them, the change of speed is what time does.
   So the theorem `Stretched.time'` applies to every quantum theory that has the symmetries of special relativity, with any masses and any interactions. The empty state, the vacuum, is the same at all speeds: for these observers nothing happens in it as a whole. Still almost all questions tell time in it.
   To show that the assumptions can be met, the second part makes the two motions for one particle of any mass. -/
namespace Horizon
open Typical Bare Beats Generate Solved Filter Stretched Kasner MeasureTheory
open scoped InnerProductSpace Topology ComplexConjugate

section vacuum
variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J] {U V : ℝ → J →ₗᵢ[ℂ] J} {l : ℝ}

/-- **Time in the vacuum.** Let `U` be the changes of speed and `V` the shifts along a ray of light, or any two motions of which the first stretches the second. Let the vacuum `Ω` stay the same under `U`, and let `V` change at least one state. Take any finite number of questions, each with two or more "yes" states, and add any amount of some fixed questions to them.
    For all amounts but countably many each of the sums tells time and law for ever, in the vacuum, and any two of them share one time. -/
theorem vacuum (h : Stretches U V l) (moves : ∃ a z, V a z ≠ z) {Ω : J} (Ω0 : Ω ≠ 0) (same : ∀ t, U t Ω = Ω) {S : Type} [Fintype S] (k : S → ℕ) :
    Chance.Sure {q : ∀ s, Fin (k s + 2) → Dom U | (∀ s, Tells U (ins U) ((innerₛₗ ℂ Ω).comp (ins U).toLinearMap) (q s)) ∧ ∀ s s', s ≠ s' → Jointly.OneTime U (ins U) (q s) (q s')} := by
  refine Stretched.time' h moves _ (fun z => ?_) (fun t x => ?_) S k
  · -- The states on which the energy is defined are everywhere, so one of them has a part in the vacuum.
    refine Ω0 (inner_self_eq_zero (𝕜 := ℂ) |>.mp (h.first.all.induction_on (p := fun x => ⟪Ω, x⟫_ℂ = 0) Ω (isClosed_eq (by fun_prop) continuous_const) fun x => ?_))
    exact LinearMap.congr_fun z x
  · show ⟪Ω, U t (ins U x)⟫_ℂ = ⟪Ω, ins U x⟫_ℂ
    conv_lhs => rw [← same t]
    exact (U t).inner_map_map _ _

end vacuum

section extend
variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A] {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

/-- A symmetry of a part that is everywhere in the space of states is one of the whole space. -/
theorem spread (j : A →ₗᵢ[ℂ] J) (dense : DenseRange j) (W : A →ₗᵢ[ℂ] A) : ∃ T : J →ₗᵢ[ℂ] J, ∀ x, T (j x) = j (W x) := by
  let T := ContinuousLinearMap.extend (j.comp W).toContinuousLinearMap j.toContinuousLinearMap dense j.isometry.isUniformInducing
  have e : ∀ x, T (j x) = j (W x) := fun x => ContinuousLinearMap.extend_eq (j.comp W).toContinuousLinearMap j.toContinuousLinearMap dense j.isometry.isUniformInducing x
  refine ⟨⟨T.toLinearMap, fun x => ?_⟩, e⟩
  show ‖T x‖ = ‖x‖
  refine dense.induction_on (p := fun x => ‖T x‖ = ‖x‖) x (isClosed_eq T.continuous.norm continuous_norm) fun a => ?_
  beta_reduce
  rw [e, j.norm_map, j.norm_map, W.norm_map]

/-- The same for a motion. -/
theorem spreads (j : A →ₗᵢ[ℂ] J) (dense : DenseRange j) {W : ℝ → A →ₗᵢ[ℂ] A} (m : Motion W) : ∃ T : ℝ → J →ₗᵢ[ℂ] J, Motion T ∧ ∀ t x, T t (j x) = j (W t x) := by
  choose T hT using fun t => spread j dense (W t)
  refine ⟨T, ⟨fun x => ?_, fun s t x => ?_, fun x => ?_⟩, hT⟩
  · exact dense.induction_on (p := fun x => T 0 x = x) x (isClosed_eq (T 0).continuous continuous_id) fun a => by beta_reduce; rw [hT, m.none]
  · exact dense.induction_on (p := fun x => T (s + t) x = T s (T t x)) x (isClosed_eq (T _).continuous ((T s).continuous.comp (T t).continuous)) fun a => by beta_reduce; rw [hT, hT, hT, m.add]
  · rw [Metric.continuous_iff]
    intro t ε ε0
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp (dense x) (ε / 3) (by positivity)
    obtain ⟨δ, δ0, hδ⟩ := Metric.continuous_iff.mp (j.continuous.comp (m.cont a)) t (ε / 3) (by positivity)
    refine ⟨δ, δ0, fun s hs => ?_⟩
    have b := hδ s hs
    simp only [Function.comp_apply, ← hT] at b
    calc dist (T s x) (T t x) ≤ dist (T s x) (T s (j a)) + dist (T s (j a)) (T t (j a)) + dist (T t (j a)) (T t x) := dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by rw [(T s).dist_map, (T t).dist_map, dist_comm (j a) x]; gcongr
      _ = ε := by ring

end extend

section particle
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A shift of the function, as a symmetry. -/
noncomputable def shift (d : I → ℝ) (t : ℝ) : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] State (volume : Measure (I → ℝ)) where
  toFun f := Drift.put (-(t • d)) f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := Drift.put_norm _ f

omit [DecidableEq I] in
theorem shift_at (d : I → ℝ) (t : ℝ) (f : State (volume : Measure (I → ℝ))) (x : I → ℝ) : shift d t f x = f (x + t • d) := by
  show f (x - -(t • d)) = _; rw [sub_neg_eq_add]

omit [DecidableEq I] in
/-- A shift is a motion without jumps. -/
theorem shifts (d : I → ℝ) : Motion (shift d) where
  none f := ext fun x => by rw [shift_at, zero_smul, add_zero]
  add s t f := ext fun x => by rw [shift_at, shift_at, shift_at, add_smul, add_assoc]
  cont f := by
    rw [continuous_iff_continuousAt]
    intro t
    -- The product with the state at the time `t` is an integral over a bounded set.
    have c : Continuous fun s => ⟪shift d s f, shift d t f⟫_ℂ := by
      have e : (fun s => ⟪shift d s f, shift d t f⟫_ℂ) = fun s => ∫ x in tsupport (shift d t f), conj (f (x + s • d)) * shift d t f x := funext fun s => by
        rw [inner_eq, setIntegral_eq_integral_of_forall_compl_eq_zero]
        · exact integral_congr_ae (Eventually.of_forall fun x => by simp only [shift_at])
        · intro x hx; rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
      rw [e]
      refine continuous_parametric_integral_of_continuous ?_ (shift d t f).2.2
      exact (Complex.continuous_conj.comp (f.2.1.comp (by fun_prop))).mul ((shift d t f).2.1.comp continuous_snd)
    have n : ∀ s, ‖shift d s f - shift d t f‖ ^ 2 = 2 * ‖f‖ ^ 2 - 2 * (⟪shift d s f, shift d t f⟫_ℂ).re := fun s => by
      rw [@norm_sub_sq ℂ, (shift d s).norm_map, (shift d t).norm_map]; show ‖f‖ ^ 2 - 2 * (⟪shift d s f, shift d t f⟫_ℂ).re + ‖f‖ ^ 2 = _; ring
    have z : Tendsto (fun s => ‖shift d s f - shift d t f‖ ^ 2) (𝓝 t) (𝓝 0) := by
      have : Continuous fun s => ‖shift d s f - shift d t f‖ ^ 2 := by simp only [n]; exact continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp c))
      simpa using this.tendsto t
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have := z.sqrt
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using this

omit [DecidableEq I] in
/-- The multiplications by a phase are a motion without jumps too. -/
theorem phases {f : (I → ℝ) → ℝ} (c : Continuous f) : Motion (Kasner.flow (μ := (volume : Measure (I → ℝ))) c) :=
  have w := Kasner.world (μ := (volume : Measure (I → ℝ))) c (ψ := 0) fun _ _ => rfl
  ⟨w.none, w.add, w.cont⟩

/-- **One particle.** The place `x i` holds how fast it goes along one direction, as a rapidity, and the other places hold its momenta across. Its momentum along the ray of light is `M x * exp (x i)`, where `M` is made from the mass and the momenta across, and does not depend on `x i`. A change of speed adds a number to `x i`.
    Then the changes of speed stretch the shifts along the ray. So there is a space of states and two motions that meet all the assumptions, whatever the mass is, and even when it is zero but not all momenta across are. -/
theorem particle (i : I) {M : (I → ℝ) → ℝ} (cM : Continuous M) (across : ∀ (x : I → ℝ) (t : ℝ), M (x + t • (Pi.single i 1 : I → ℝ)) = M x) {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J] (j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J) (dense : DenseRange j) :
    ∃ U V : ℝ → J →ₗᵢ[ℂ] J, Stretches U V 1 ∧ (∀ t f, U t (j f) = j (shift (Pi.single i 1) t f)) ∧
      ∀ s f, V s (j f) = j (Kasner.flow (f := fun x => M x * Real.exp (x i)) (cM.mul (by fun_prop)) s f) := by
  obtain ⟨U, mU, hU⟩ := spreads j dense (shifts (Pi.single i 1 : I → ℝ))
  obtain ⟨V, mV, hV⟩ := spreads j dense (phases (f := fun x : I → ℝ => M x * Real.exp (x i)) (cM.mul (by fun_prop)))
  refine ⟨U, V, ⟨mU, mV, one_ne_zero, fun t s x => ?_⟩, hU, hV⟩
  refine dense.induction_on (p := fun x => U t (V s x) = V (Real.exp (1 * t) * s) (U t x)) x (isClosed_eq ((U t).continuous.comp (V s).continuous) ((V _).continuous.comp (U t).continuous)) fun f => ?_
  beta_reduce
  rw [hV, hU, hU, hV]
  refine congrArg j (ext fun x => ?_)
  rw [shift_at, flow_at, flow_at, shift_at, across, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, one_mul, Real.exp_add]
  congr 2; ring

omit [DecidableEq I] in
/-- It moves, unless it has neither mass nor momentum across. -/
theorem moving (i : I) {M : (I → ℝ) → ℝ} (cM : Continuous M) (some : ∃ x, M x ≠ 0) : ∃ (a : ℝ) (f : State (volume : Measure (I → ℝ))), Kasner.flow (f := fun x => M x * Real.exp (x i)) (cM.mul (by fun_prop)) a f ≠ f := by
  obtain ⟨p, hp⟩ := some
  obtain ⟨ρ, ρ0, near⟩ := Metric.eventually_nhds_iff.mp (cM.continuousAt.eventually_ne hp)
  obtain ⟨g, _, g0, hg⟩ := Origin.bump p ρ0
  obtain ⟨x, hx⟩ : ∃ x, g x ≠ 0 := by
    by_contra n; push_neg at n; exact g0 (ext n)
  have e0 : M x * Real.exp (x i) ≠ 0 := mul_ne_zero (near (hg x hx)) (Real.exp_pos _).ne'
  refine ⟨Real.pi / (M x * Real.exp (x i)), g, fun h => hx ?_⟩
  have := congrArg (fun f : State (volume : Measure (I → ℝ)) => f x) h
  simp only [flow_at, div_mul_cancel₀ _ e0] at this
  rw [phase, neg_mul, mul_comm Complex.I, Complex.exp_neg, Complex.exp_pi_mul_I] at this
  norm_num at this
  linear_combination (-1 / 2 : ℂ) * this

end particle

#print axioms vacuum
#print axioms spreads
#print axioms shifts
#print axioms particle
#print axioms moving
end Horizon
