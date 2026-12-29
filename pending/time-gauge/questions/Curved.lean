import Walls
import Solved
import Byparts
import Mathlib.MeasureTheory.Function.L2Space

/- Curved universes, without any assumption about the energy operator. The constraint is a sum of squares of momenta, of either sign, and a potential. If the potential fades away in one direction, there is an energy operator, there are states that never change, and in all of them almost every question tells time and law for ever. -/
namespace Curved
open Kasner MeasureTheory Filter Metric Typical Bare Beats Flight Origin Walls Generate Solved Byparts
open scoped Topology InnerProductSpace ComplexConjugate

variable {I : Type*} [Fintype I] [DecidableEq I] {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- The constraint on smooth states: the squares of the momenta with their factors, and a potential. -/
noncomputable def rule (c : I → ℝ) (W : (I → ℝ) → ℝ) (f : (I → ℝ) → ℂ) (x : I → ℝ) : ℂ := kin c f x + W x * f x

/-- **An energy operator for the constraint.** `V` is a group of symmetries of the space of states `J`, and the energy operator that generates it does to every smooth state what the constraint says. There may be more than one. -/
structure Energy (j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J) (c : I → ℝ) (W : (I → ℝ) → ℝ) (V : ℝ → J →ₗᵢ[ℂ] J) : Prop where
  none : ∀ x, V 0 x = x
  add : ∀ s t x, V (s + t) x = V s (V t x)
  cont : ∀ x, Continuous fun t => V t x
  acts : ∀ f g : State (volume : Measure (I → ℝ)), ContDiff ℝ 2 f → (∀ x, g x = rule c W f x) → HasDerivAt (fun t => V t (j f)) (-Complex.I • j g) 0

/-- The smooth states. -/
def smooth (I : Type*) [Fintype I] : Submodule ℂ (State (volume : Measure (I → ℝ))) where
  carrier := {f | ContDiff ℝ 2 f}
  zero_mem' := (contDiff_const : ContDiff ℝ 2 fun _ : I → ℝ => (0 : ℂ))
  add_mem' a b := ContDiff.add (𝕜 := ℝ) (n := 2) a b
  smul_mem' z x h := (contDiff_const (c := z)).mul (show ContDiff ℝ 2 x from h)

theorem kin_add (c : I → ℝ) {f g : (I → ℝ) → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : I → ℝ) : kin c (fun x => f x + g x) x = kin c f x + kin c g x := by
  have s : ∀ {f g : (I → ℝ) → ℂ}, ContDiff ℝ 1 f → ContDiff ℝ 1 g → ∀ i x, slope i (fun x => f x + g x) x = slope i f x + slope i g x := fun hf hg i x => by
    have := (slope_has (hf.differentiable le_rfl) i x).add (slope_has (hg.differentiable le_rfl) i x)
    rw [slope_of this, slope_at (hf.differentiable le_rfl), slope_at (hg.differentiable le_rfl)]
  have h1 : ∀ {f : (I → ℝ) → ℂ}, ContDiff ℝ 2 f → ContDiff ℝ 1 f := fun h => h.of_le one_le_two
  unfold kin
  rw [← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show slope i (fun x => f x + g x) = fun x => slope i f x + slope i g x from funext (s (h1 hf) (h1 hg) i), s (slope_smooth (m := 1) hf i) (slope_smooth (m := 1) hg i), mul_add]

theorem kin_smul (c : I → ℝ) (z : ℂ) {f : (I → ℝ) → ℂ} (hf : ContDiff ℝ 2 f) (x : I → ℝ) : kin c (fun x => z * f x) x = z * kin c f x := by
  have s : ∀ {f : (I → ℝ) → ℂ}, ContDiff ℝ 1 f → ∀ i x, slope i (fun x => z * f x) x = z * slope i f x := fun hf i x => by
    have := (slope_has (hf.differentiable le_rfl) i x).const_mul z
    rw [slope_of this, slope_at (hf.differentiable le_rfl)]
  unfold kin
  rw [mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show slope i (fun x => z * f x) = fun x => z * slope i f x from funext (s (hf.of_le one_le_two) i), s (slope_smooth (m := 1) hf i)]; ring

variable {c : I → ℝ} {W : (I → ℝ) → ℝ} (cW : Continuous W)

/-- The constraint takes a smooth state to a state. -/
noncomputable def ruled (c : I → ℝ) : smooth I →ₗ[ℂ] State (volume : Measure (I → ℝ)) where
  toFun f := moved c f.1 f.2 + mul (g := fun x => (W x : ℂ)) (Complex.continuous_ofReal.comp cW) f.1
  map_add' f g := ext fun x => by
    show kin c (fun x => f.1 x + g.1 x) x + W x * (f.1 x + g.1 x) = kin c f.1 x + W x * f.1 x + (kin c g.1 x + W x * g.1 x)
    rw [kin_add c (show ContDiff ℝ 2 f.1 from f.2) (show ContDiff ℝ 2 g.1 from g.2)]; ring
  map_smul' z f := ext fun x => by
    show kin c (fun x => z * f.1 x) x + W x * (z * f.1 x) = z * (kin c f.1 x + W x * f.1 x)
    rw [kin_smul c z (show ContDiff ℝ 2 f.1 from f.2)]; ring

theorem ruled_at (f : smooth I) (x : I → ℝ) : ruled cW c f x = rule c W f.1 x := rfl

theorem ruled_swap (f g : smooth I) : ⟪ruled cW c f, g.1⟫_ℂ = ⟪f.1, ruled cW c g⟫_ℂ := by
  show ⟪moved c f.1 f.2 + _, g.1⟫_ℂ = ⟪f.1, moved c g.1 g.2 + _⟫_ℂ
  rw [inner_add_left, inner_add_right, kin_swap c f.1 g.1 f.2 g.2]
  congr 1
  rw [inner_eq, inner_eq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show conj ((W x : ℂ) * f.1 x) * g.1 x = conj (f.1 x) * (W x * g.1 x)
  rw [map_mul, Complex.conj_ofReal]; ring

variable {j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J} (dense : DenseRange j)

include dense in
omit [DecidableEq I] in
/-- The smooth states come close to every state of the universe. -/
theorem fill : DenseRange fun f : smooth I => j f.1 := fun x => by
  rw [Metric.mem_closure_iff]
  intro ε e
  obtain ⟨_, ⟨f, rfl⟩, hf⟩ := Metric.mem_closure_iff.mp (dense x) (ε / 2) (half_pos e)
  obtain ⟨g, hg, h⟩ := close f (half_pos (half_pos e))
  refine ⟨_, ⟨⟨g, hg⟩, rfl⟩, ?_⟩
  have : dist (j f) (j g) ≤ ε / 2 / 2 := by rw [j.dist_map, dist_eq_norm]; exact h
  linarith [dist_triangle x (j f) (j g)]

/-- The mirror image as a map. -/
def mir (I : Type*) [Fintype I] : State (volume : Measure (I → ℝ)) →ₛₗ[starRingEnd ℂ] State (volume : Measure (I → ℝ)) where
  toFun := mirror
  map_add' _ _ := ext fun _ => map_add _ _ _
  map_smul' _ _ := ext fun _ => map_mul _ _ _

omit [DecidableEq I] in
theorem mir_norm (f : State (volume : Measure (I → ℝ))) : ‖mir I f‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Kasner.sq, Kasner.sq]
  exact integral_congr_ae (Eventually.of_forall fun x => congrArg (· ^ 2) (Complex.norm_conj (f x)))

variable [CompleteSpace J]

include dense cW in
/-- **There is an energy operator**, for every potential. -/
theorem exists_energy (c : I → ℝ) : ∃ V, Energy j c W V := by
  -- The mirror image on all states of the universe.
  let M : State (volume : Measure (I → ℝ)) →SL[starRingEnd ℂ] J := (j.toLinearMap.comp (mir I)).mkContinuous 1 fun f => by
    show ‖j (mir I f)‖ ≤ _; rw [j.norm_map, mir_norm, one_mul]
  let K : J →SL[starRingEnd ℂ] J := M.extend j.toContinuousLinearMap dense j.isometry.isUniformInducing
  have Kj : ∀ f, K (j f) = j (mir I f) := fun f => ContinuousLinearMap.extend_eq _ _ dense j.isometry.isUniformInducing f
  have Kn : ∀ x, ‖K x‖ = ‖x‖ := fun x => dense.induction_on (p := fun x => ‖K x‖ = ‖x‖) x (isClosed_eq K.continuous.norm continuous_norm) fun f => by show ‖K (j f)‖ = ‖j f‖; rw [Kj, j.norm_map, j.norm_map, mir_norm]
  have mm : ∀ f, mir I (mir I f) = f := fun f => ext fun x => Complex.conj_conj _
  have KK : ∀ x, K (K x) = x := fun x => dense.induction_on (p := fun x => K (K x) = x) x (isClosed_eq (K.continuous.comp K.continuous) continuous_id) fun f => by show K (K (j f)) = j f; rw [Kj, Kj, mm]
  -- The constraint on the smooth states.
  let e : smooth I →ₗ[ℂ] J := j.toLinearMap ∘ₗ (smooth I).subtype
  have ei : Function.Injective e := j.injective.comp Subtype.val_injective
  let E := LinearEquiv.ofInjective e ei
  let H₀ : LinearMap.range e →ₗ[ℂ] J := (j.toLinearMap ∘ₗ ruled cW c) ∘ₗ E.symm.toLinearMap
  have hH : ∀ f : smooth I, H₀ ⟨j f.1, f, rfl⟩ = j (ruled cW c f) := fun f => by
    show j (ruled cW c (E.symm ⟨e f, f, rfl⟩)) = _
    rw [show E.symm ⟨e f, f, rfl⟩ = f from E.symm_apply_apply f]
  have Kmem : ∀ x : LinearMap.range e, K x ∈ LinearMap.range e := by
    rintro ⟨_, f, rfl⟩
    exact ⟨⟨mirror f.1, mirror_smooth f.2⟩, (Kj f.1).symm⟩
  obtain ⟨V, V0, Va, Vc, d⟩ := exists_group (LinearMap.range e) (by
      have := fill (I := I) dense
      exact this.mono (by rintro _ ⟨f, rfl⟩; exact ⟨f, rfl⟩)) H₀ (by
      rintro ⟨_, f, rfl⟩ ⟨_, g, rfl⟩
      show ⟪H₀ ⟨j f.1, f, rfl⟩, j g.1⟫_ℂ = ⟪j f.1, H₀ ⟨j g.1, g, rfl⟩⟫_ℂ
      rw [hH, hH, j.inner_map_map, j.inner_map_map, ruled_swap]) K (map_add K) (fun z x => by rw [map_smulₛₗ]) Kn KK Kmem (by
      rintro ⟨_, f, rfl⟩
      have q : (⟨K (e f), Kmem ⟨e f, f, rfl⟩⟩ : LinearMap.range e) = ⟨j (mirror f.1), ⟨mirror f.1, mirror_smooth f.2⟩, rfl⟩ := Subtype.ext (Kj f.1)
      show H₀ ⟨K (e f), _⟩ = K (H₀ ⟨j f.1, f, rfl⟩)
      rw [q, hH, hH ⟨mirror f.1, mirror_smooth f.2⟩, Kj]
      congr 1
      refine ext fun x => ?_
      show kin c (fun x => conj (f.1 x)) x + W x * conj (f.1 x) = conj (kin c f.1 x + W x * f.1 x)
      rw [kin_mirror, map_add, map_mul, Complex.conj_ofReal])
  refine ⟨V, V0, Va, Vc, fun f g fs hg => ?_⟩
  have := d ⟨j f, ⟨f, fs⟩, rfl⟩
  rw [hH ⟨f, fs⟩, show ruled cW c ⟨f, fs⟩ = g from ext fun x => (hg x).symm] at this
  exact this

omit [CompleteSpace J] in
/-- What the energy operator does to a smooth state. -/
theorem Energy.gen {V : ℝ → J →ₗᵢ[ℂ] J} (e : Energy j c W V) {f g : State (volume : Measure (I → ℝ))} (fs : ContDiff ℝ 2 f) (hg : ∀ x, g x = rule c W f x) : ∃ d : Dom V, ins V d = j f ∧ gen V d = j g := by
  obtain ⟨h, q⟩ := gen_eq (e.acts f g fs hg)
  exact ⟨⟨j f, h⟩, rfl, q⟩

include dense cW in
omit [CompleteSpace J] in
theorem Energy.all {V : ℝ → J →ₗᵢ[ℂ] J} (e : Energy j c W V) : DenseRange (ins V) := by
  refine (fill (I := I) dense).mono ?_
  rintro _ ⟨f, rfl⟩
  obtain ⟨d, hd, -⟩ := e.gen (g := ruled cW c f) f.2 fun x => ruled_at cW f x
  exact ⟨d, hd⟩

/-- A state made `t` times as wide. -/
noncomputable def wide (f : State (volume : Measure (I → ℝ))) {t : ℝ} (h : 0 < t) : State (volume : Measure (I → ℝ)) :=
  ⟨fun x => size I t * f (t⁻¹ • x), continuous_const.mul (f.2.1.comp (continuous_const_smul _)), (f.2.2.comp_homeomorph (Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero h.ne'))).mul_left⟩

omit [DecidableEq I] in
theorem wide_norm (f : State (volume : Measure (I → ℝ))) {t : ℝ} (h : 0 < t) : ‖wide f h‖ = ‖f‖ := by
  rw [← spread_norm (fun _ => 1) f h]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Kasner.sq, Kasner.sq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show ‖(size I t : ℂ) * f (t⁻¹ • x)‖ ^ 2 = ‖spread _ f t x‖ ^ 2
  rw [spread_at _ f h]; unfold wave
  rw [norm_mul, norm_mul, norm_mul, phase_norm, mul_one]

theorem wide_kin (c : I → ℝ) {f : (I → ℝ) → ℂ} (h : ContDiff ℝ 2 f) (t : ℝ) (x : I → ℝ) : kin c (fun x => size I t * f (t⁻¹ • x)) x = (t : ℂ)⁻¹ ^ 2 * (size I t * kin c f (t⁻¹ • x)) := by
  have s : ∀ {f : (I → ℝ) → ℂ} (z : ℂ), ContDiff ℝ 1 f → ∀ i x, slope i (fun x => z * f (t⁻¹ • x)) x = z * (t : ℂ)⁻¹ * slope i f (t⁻¹ • x) := fun {f} z hf i x => by
    have d : HasDerivAt (fun s : ℝ => f (t⁻¹ • x + s • dir i)) (slope i f (t⁻¹ • x)) (t⁻¹ * 0) := by
      rw [mul_zero, slope_at (hf.differentiable le_rfl)]; exact slope_has (hf.differentiable le_rfl) _ _
    have l : HasDerivAt (fun s : ℝ => t⁻¹ * s) t⁻¹ 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul t⁻¹
    have := (d.scomp (0 : ℝ) l).const_mul z
    rw [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc] at this
    refine slope_of (this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
    show z * f _ = z * f _
    rw [smul_add, smul_smul]
  unfold kin
  rw [mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show slope i (fun x => size I t * f (t⁻¹ • x)) = fun x => size I t * (t : ℂ)⁻¹ * slope i f (t⁻¹ • x) from funext (s _ (h.of_le one_le_two) i), s _ (slope_smooth (m := 1) h i)]; ring

omit [CompleteSpace J] in
/-- **The constraint nearly holds** in some states of finite length, as nearly as one likes: in wide states that live where the potential has faded away. -/
theorem null (cW : Continuous W) {V : ℝ → J →ₗᵢ[ℂ] J} (e : Energy j c W V) {p : I → ℝ} (fade : Fading (fun x => (W x : ℂ)) p) {ε : ℝ} (ε0 : 0 < ε) : ∃ x : Dom V, ‖x‖ = 1 ∧ ‖gen V x‖ ≤ ε := by
  obtain ⟨O, o, m, T, K, K0, b⟩ := fade
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.mp o p m
  obtain ⟨f, fs, f0, near⟩ := bump p r0
  have N0 : 0 < ‖f‖ := norm_pos_iff.mpr f0
  let B := ‖moved c f fs‖ + K * ‖f‖
  have B0 : 0 ≤ B := by positivity
  let t := max (max T 1) (B / (ε * ‖f‖))
  have t1 : 1 ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have t0 : 0 < t := by linarith
  have tB : B / t ^ 2 ≤ ε * ‖f‖ := by
    have := le_max_right (max T 1) (B / (ε * ‖f‖))
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ (by positivity)]
    have h : B ≤ t * (ε * ‖f‖) := this
    nlinarith [mul_pos ε0 N0, mul_nonneg (mul_pos ε0 N0).le (mul_nonneg t0.le (by linarith : 0 ≤ t - 1))]
  have ws : ContDiff ℝ 2 (wide f t0) := contDiff_const.mul (fs.comp (contDiff_const_smul _))
  let g : State (volume : Measure (I → ℝ)) := ((t : ℂ)⁻¹ ^ 2) • wide (moved c f fs) t0 + mul (g := fun x => (W x : ℂ)) (Complex.continuous_ofReal.comp cW) (wide f t0)
  obtain ⟨d, hd, hg⟩ := e.gen (g := g) ws fun x => by
    show (t : ℂ)⁻¹ ^ 2 * (size I t * kin c f (t⁻¹ • x)) + W x * _ = kin c (fun x => size I t * f (t⁻¹ • x)) x + _
    rw [wide_kin c fs]
  have nd : ‖d‖ = ‖f‖ := by rw [← (ins V).norm_map, hd, j.norm_map, wide_norm]
  have ng : ‖g‖ ≤ B / t ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    have a : ‖mul (g := fun x => (W x : ℂ)) (Complex.continuous_ofReal.comp cW) (wide f t0)‖ ≤ K / t ^ 2 * ‖wide f t0‖ := bound (by positivity) fun x => by
      show ‖(W x : ℂ) * wide f t0 x‖ ≤ _
      by_cases z : f (t⁻¹ • x) = 0
      · rw [show wide f t0 x = size I t * f (t⁻¹ • x) from rfl, z, mul_zero, mul_zero, norm_zero, mul_zero]
      · have := b t ((le_max_left _ _).trans (le_max_left _ _)) _ (hr (mem_ball.mpr (near _ z)))
        rw [smul_smul, mul_inv_cancel₀ t0.ne', one_smul] at this
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    rw [wide_norm] at a
    rw [norm_smul, wide_norm, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos t0]
    calc _ ≤ t⁻¹ ^ 2 * ‖moved c f fs‖ + K / t ^ 2 * ‖f‖ := add_le_add le_rfl a
      _ = B / t ^ 2 := by show _ = (‖moved c f fs‖ + K * ‖f‖) / t ^ 2; field_simp
  refine ⟨((‖f‖⁻¹ : ℝ) : ℂ) • d, ?_, ?_⟩
  · rw [norm_smul, nd, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ N0.ne']
  · rw [map_smul, norm_smul, hg, j.norm_map, Complex.norm_real, norm_inv, norm_norm, inv_mul_le_iff₀ N0, mul_comm ‖f‖]
    exact ng.trans tB

/-- **Time emerges**, for a constraint. There is an energy operator for the constraint. Whichever one takes, there are states that never change, and in each of them almost every question with two or more "yes" states tells time and law, for ever. -/
def Emerges (j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J) (c : I → ℝ) (W : (I → ℝ) → ℝ) : Prop :=
  (∃ V, Energy j c W V) ∧ ∀ (V : ℝ → J →ₗᵢ[ℂ] J) (e : Energy j c W V), (∃ ψ : Dom V →ₗ[ℂ] ℂ, ψ ≠ 0 ∧ ∀ t x, ψ (move V e.add t x) = ψ x) ∧
    ∀ ψ : Dom V →ₗ[ℂ] ℂ, ψ ≠ 0 → (∀ t x, ψ (move V e.add t x) = ψ x) → ∀ k, Dense {c : Fin (k + 2) → Dom V | Tells V (ins V) ψ c}

include dense cW in
/-- **Time in a curved universe.** Let the constraint be a sum of squares of finitely many momenta, each with a factor that is not zero, of either sign, and a continuous potential `W` that fades away in one direction `p`.
    There is an energy operator. Whichever one takes, there are states that are not zero and never change, and in each of them, near every question with two or more "yes" states, there is one that tells time and law, for ever. -/
theorem emerges (c0 : ∀ i, c i ≠ 0) {p : I → ℝ} (p0 : p ≠ 0) (fade : Fading (fun x => (W x : ℂ)) p) : Emerges j c W :=
  ⟨exists_energy cW dense c, fun _ e => ⟨unchanging e.none e.add e.cont fun _ ε0 => null cW e fade ε0, fun _ ψ0 still k =>
    potential (world e.none e.add e.cont still) (e.all cW dense) (fine e.none e.add (e.all cW dense) ψ0 still) c0 (Complex.continuous_ofReal.comp cW) (fun _ _ fs hg => e.gen fs hg) p0 fade k⟩⟩

omit [DecidableEq I] in
/-- There is such a space of states: the functions with a square that has a finite integral, or the closure of the states in them. -/
theorem room (I : Type) [Fintype I] : ∃ (J : Submodule ℂ (Lp ℂ 2 (volume : Measure (I → ℝ)))) (j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J), IsClosed (J : Set (Lp ℂ 2 (volume : Measure (I → ℝ)))) ∧ DenseRange j := by
  have mem : ∀ f : State (volume : Measure (I → ℝ)), MemLp (fun x => f x) 2 (volume : Measure (I → ℝ)) := fun f => f.2.1.memLp_of_hasCompactSupport f.2.2
  let l : State (volume : Measure (I → ℝ)) →ₗ[ℂ] Lp ℂ 2 (volume : Measure (I → ℝ)) := { toFun := fun f => (mem f).toLp _, map_add' := fun f g => MemLp.toLp_add (mem f) (mem g), map_smul' := fun z f => MemLp.toLp_const_smul z (mem f) }
  let i : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (I → ℝ)) := l.isometryOfInner fun f g => by
    rw [L2.inner_def, inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [(mem f).coeFn_toLp, (mem g).coeFn_toLp] with x a b
    show ⟪(l f) x, (l g) x⟫_ℂ = _
    rw [show (l f) x = f x from a, show (l g) x = g x from b, RCLike.inner_apply, mul_comm]
  let R := LinearMap.range i.toLinearMap
  refine ⟨R.topologicalClosure, ⟨i.toLinearMap.codRestrict _ fun f => R.le_topologicalClosure ⟨f, rfl⟩, fun f => i.norm_map f⟩, R.isClosed_topologicalClosure, fun y => ?_⟩
  rw [Metric.mem_closure_iff]
  intro ε e
  obtain ⟨_, ⟨f, rfl⟩, h⟩ := Metric.mem_closure_iff.mp (show (y : Lp ℂ 2 (volume : Measure (I → ℝ))) ∈ closure (R : Set _) from y.2) ε e
  exact ⟨_, ⟨f, rfl⟩, h⟩

#print axioms exists_energy
#print axioms null
#print axioms emerges
#print axioms room
end Curved
