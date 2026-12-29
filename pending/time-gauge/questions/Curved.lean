import Walls
import Founded

/- Curved universes, without any assumption about the energy operator. The constraint is a sum of squares of momenta, of either sign, and a potential. If the potential fades away in one direction, there is an energy operator, there are states that never change, and in all of them almost every question tells time and law for ever. -/
namespace Curved
open Kasner MeasureTheory Filter Metric Typical Bare Beats Flight Origin Walls Generate Solved Byparts Founded
open scoped Topology InnerProductSpace ComplexConjugate

variable {I : Type*} [Fintype I] [DecidableEq I] {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- The constraint on smooth states: the squares of the momenta with their factors, and a potential. -/
noncomputable def rule (c : I → ℝ) (W : (I → ℝ) → ℝ) (f : (I → ℝ) → ℂ) (x : I → ℝ) : ℂ := kin c f x + W x * f x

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

variable {j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J}

theorem rule_mirror (c : I → ℝ) (W : (I → ℝ) → ℝ) (f : (I → ℝ) → ℂ) (x : I → ℝ) : rule c W (fun x => conj (f x)) x = conj (rule c W f x) := by
  unfold rule; rw [kin_mirror, map_add, map_mul, Complex.conj_ofReal]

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

/-- **The constraint nearly holds** in some states of finite length, as nearly as one likes: in wide states that live where the potential has faded away. -/
theorem null (cW : Continuous W) {V : ℝ → J →ₗᵢ[ℂ] J} (e : Energy j (rule c W) V) {p : I → ℝ} (fade : Fading (fun x => (W x : ℂ)) p) {ε : ℝ} (ε0 : 0 < ε) : ∃ x : Dom V, ‖x‖ = 1 ∧ ‖gen V x‖ ≤ ε := by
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

/-- **Time in a curved universe.** Let the constraint be a sum of squares of finitely many momenta, each with a factor that is not zero, of either sign, and a continuous potential `W` that fades away in one direction `p`.
    There is an energy operator. Whichever one takes, there are states that are not zero and never change, and in each of them, near every question with two or more "yes" states, there is one that tells time and law, for ever. -/
theorem emerges [CompleteSpace J] (dense : DenseRange j) (cW : Continuous W) (c0 : ∀ i, c i ≠ 0) {p : I → ℝ} (p0 : p ≠ 0) (fade : Fading (fun x => (W x : ℂ)) p) : Emerges j (rule c W) :=
  Founded.emerges dense (ruled cW c) (ruled_at cW) (ruled_swap cW) (rule_mirror c W) (fun V e => by
    obtain ⟨O, o, m, T, K, K0, f⟩ := fades (A := Unit) (ι := ins V) (H := gen V) (j := j) (c := c) (W := fun _ x => (W x : ℂ)) (fun _ => Complex.continuous_ofReal.comp cW) (N := fun _ => j.toLinearMap) (C := fun _ => 1) (fun _ f => by rw [one_mul]; exact (j.norm_map f).le)
      (fun f g h fs hg hh => by
        obtain ⟨d, hd, e⟩ := e.gen (f := f) (g := g + h ()) fs fun x => by rw [add_at, hg, hh]; rfl
        exact ⟨d, hd, by rw [e, map_add]; simp⟩) (fun _ => fade)
    obtain ⟨ψ, -, still⟩ := unchanging e.none e.add e.cont fun _ ε0 => null cW e fade ε0
    exact Origin.away (world e.none e.add e.cont still) c0 o m p0 K0 f) fun _ e _ ε0 => null cW e fade ε0

#print axioms null
#print axioms emerges
end Curved
