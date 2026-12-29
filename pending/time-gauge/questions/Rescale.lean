import Hubble
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/- Fields with mass in a universe that grows. When the sizes grow, the fields shrink. A field without a direction shrinks as one over the square root of the volume, a field with a direction, such as the one of the W and Z particles, as one over the square root of the length. So it is better to use the field times the factor by which it shrinks. Here the states and the constraint are written with it. -/
namespace Rescale
open Kasner MeasureTheory Filter Metric Flight Founded Drift Hubble
open scoped Topology InnerProductSpace ComplexConjugate

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- The quantities without the fields. -/
def low (x : I ⊕ K → ℝ) : I → ℝ := fun i => x (Sum.inl i)

/-- The logarithm of the factor that belongs to the field `k`. It is made of the logarithms of the sizes and of the distortions, each with its own number `a k i`. -/
def gain (a : K → I → ℝ) (k : K) (x : I → ℝ) : ℝ := ∑ i, a k i * x i

variable (a : K → I → ℝ)

omit [Fintype K] [DecidableEq I] [DecidableEq K] in
theorem gain_smooth {m : WithTop ℕ∞} (k : K) : ContDiff ℝ m (gain a k) := ContDiff.sum fun _ _ => contDiff_const.mul (contDiff_apply ℝ ℝ _)

omit [Fintype K] [DecidableEq I] [DecidableEq K] in
theorem gain_add (k : K) (x y : I → ℝ) : gain a k (x + y) = gain a k x + gain a k y := by
  unfold gain; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring

omit [Fintype K] [DecidableEq I] [DecidableEq K] in
theorem gain_smul (k : K) (s : ℝ) (x : I → ℝ) : gain a k (s • x) = s * gain a k x := by
  unfold gain; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring

omit [Fintype K] [DecidableEq K] in
theorem gain_dir (k : K) (i : I) : gain a k (dir i) = a k i := by
  unfold gain; simp [dir_at]

omit [DecidableEq I] [Fintype K] [DecidableEq K] in
theorem gain_low (k : K) : Continuous fun x : I ⊕ K → ℝ => gain a k (low x) := (gain_smooth (m := 0) a k).continuous.comp (continuous_pi fun _ => continuous_apply _)

/-- Every field times its factor. -/
noncomputable def swell (x : I ⊕ K → ℝ) : I ⊕ K → ℝ := Sum.elim (fun i => x (Sum.inl i)) fun k => Real.exp (gain a k (low x)) * x (Sum.inr k)

omit [DecidableEq I] [Fintype K] [DecidableEq K] in
theorem swell_cont : Continuous (swell a) := continuous_pi fun b => by
  rcases b with i | k
  · exact continuous_apply _
  · exact (Real.continuous_exp.comp (gain_low a k)).mul (continuous_apply _)

/-- The way back is the same with the other sign. -/
noncomputable def turn : (I ⊕ K → ℝ) ≃ₜ (I ⊕ K → ℝ) where
  toFun := swell a
  invFun x := Sum.elim (fun i => x (Sum.inl i)) fun k => Real.exp (-gain a k (low x)) * x (Sum.inr k)
  left_inv x := funext fun b => by
    rcases b with i | k
    · rfl
    · show Real.exp (-gain a k (low x)) * (Real.exp (gain a k (low x)) * x (Sum.inr k)) = _
      rw [← mul_assoc, ← Real.exp_add]; simp
  right_inv x := funext fun b => by
    rcases b with i | k
    · rfl
    · show Real.exp (gain a k (low x)) * (Real.exp (-gain a k (low x)) * x (Sum.inr k)) = _
      rw [← mul_assoc, ← Real.exp_add]; simp
  continuous_toFun := swell_cont a
  continuous_invFun := continuous_pi fun b => by
    rcases b with i | k
    · exact continuous_apply _
    · exact (Real.continuous_exp.comp (gain_low a k).neg).mul (continuous_apply _)

/-- Every quantity stretched by its own factor. -/
theorem stretch {l : K → ℝ} (l0 : ∀ k, 0 < l k) (F : (K → ℝ) → ℝ) : ∫ y : K → ℝ, (∏ k, l k) * F (fun k => l k * y k) = ∫ y, F y := by
  have d : (Matrix.diagonal l).det ≠ 0 := by rw [Matrix.det_diagonal]; exact (Finset.prod_pos fun k _ => l0 k).ne'
  have m := Real.map_matrix_volume_pi_eq_smul_volume_pi d
  have p : 0 < ∏ k, l k := Finset.prod_pos fun k _ => l0 k
  have e : (fun y : K → ℝ => (Matrix.toLin' (Matrix.diagonal l)) y) = fun y k => l k * y k := funext fun y => funext fun k => by
    rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have emb : MeasurableEmbedding (Matrix.toLin' (Matrix.diagonal l)) := by
    rw [show (⇑(Matrix.toLin' (Matrix.diagonal l)) : (K → ℝ) → K → ℝ) = Homeomorph.piCongrRight fun k => Homeomorph.mulLeft₀ (l k) (l0 k).ne' from e]
    exact Homeomorph.measurableEmbedding _
  have c : ∫ y : K → ℝ, F (fun k => l k * y k) = (∏ k, l k)⁻¹ * ∫ y, F y := by
    calc _ = ∫ y, F ((Matrix.toLin' (Matrix.diagonal l)) y) := by simp only [show ∀ y, (Matrix.toLin' (Matrix.diagonal l)) y = fun k => l k * y k from congrFun e]
      _ = ∫ y, F y ∂(Measure.map (Matrix.toLin' (Matrix.diagonal l)) volume) := (emb.integral_map F).symm
      _ = _ := by rw [m, integral_smul_measure, Matrix.det_diagonal, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr p), smul_eq_mul]
  rw [integral_const_mul, c, ← mul_assoc, mul_inv_cancel₀ p.ne', one_mul]

/-- The square root of all factors. -/
noncomputable def root (x : I ⊕ K → ℝ) : ℝ := Real.exp (1 / 2 * ∑ k, gain a k (low x))

omit [DecidableEq I] [DecidableEq K] in
theorem root_sq (x : I ⊕ K → ℝ) : root a x ^ 2 = ∏ k, Real.exp (gain a k (low x)) := by
  unfold root
  rw [← Real.exp_nat_mul, ← Real.exp_sum]; congr 1; push_cast; ring

omit [DecidableEq I] [DecidableEq K] in
theorem root_cont : Continuous (root a) := Real.continuous_exp.comp (continuous_const.mul (continuous_finset_sum _ fun k _ => gain_low a k))

omit [DecidableEq I] in
/-- The sum over all quantities does not change. -/
theorem same {F : (I ⊕ K → ℝ) → ℝ} (c : Continuous F) (s : HasCompactSupport F) : ∫ x, root a x ^ 2 * F (swell a x) = ∫ x, F x := by
  let e := (MeasurableEquiv.sumPiEquivProdPi fun _ : I ⊕ K => ℝ).symm
  have m : MeasurePreserving e volume volume := volume_measurePreserving_sumPiEquivProdPi_symm fun _ : I ⊕ K => ℝ
  have ec : Continuous e := (Homeomorph.sumPiEquivProdPi I K fun _ => ℝ).symm.continuous
  have rc : Continuous (root a) := root_cont a
  have G1 : Integrable (fun x => root a x ^ 2 * F (swell a x)) (volume : Measure (I ⊕ K → ℝ)) :=
    ((rc.pow 2).mul (c.comp (swell_cont a))).integrable_of_hasCompactSupport (s.comp_homeomorph (turn a)).mul_left
  have G2 : Integrable F (volume : Measure (I ⊕ K → ℝ)) := c.integrable_of_hasCompactSupport s
  have G1' := (m.integrable_comp_emb e.measurableEmbedding).mpr G1
  have G2' := (m.integrable_comp_emb e.measurableEmbedding).mpr G2
  rw [← m.integral_comp e.measurableEmbedding, ← m.integral_comp e.measurableEmbedding F]
  rw [Measure.volume_eq_prod] at G1' G2' ⊢
  refine (integral_prod _ G1').trans (Eq.trans ?_ (integral_prod _ G2').symm)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show ∫ y, root a (e (x, y)) ^ 2 * F (swell a (e (x, y))) = ∫ y, F (e (x, y))
  rw [← stretch (l := fun k => Real.exp (gain a k x)) (fun k => Real.exp_pos _) fun y => F (e (x, y))]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show root a (e (x, y)) ^ 2 * F (swell a (e (x, y))) = (∏ k, Real.exp (gain a k x)) * F (e (x, fun k => Real.exp (gain a k x) * y k))
  rw [root_sq]
  congr 2

/-- A function of the fields times their factors, as a function of the fields. -/
noncomputable def fit (f : (I ⊕ K → ℝ) → ℂ) (x : I ⊕ K → ℝ) : ℂ := (root a x : ℂ) * f (swell a x)

/-- The same for states. -/
noncomputable def fits (f : State (volume : Measure (I ⊕ K → ℝ))) : State (volume : Measure (I ⊕ K → ℝ)) :=
  ⟨fit a f, (Complex.continuous_ofReal.comp (root_cont a)).mul (f.2.1.comp (swell_cont a)), (f.2.2.comp_homeomorph (turn a)).mul_left⟩

omit [DecidableEq I] in
theorem fits_norm (f : State (volume : Measure (I ⊕ K → ℝ))) : ‖fits a f‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Kasner.sq, Kasner.sq, ← same a (F := fun x => ‖f x‖ ^ 2) (f.2.1.norm.pow 2) (f.2.2.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show ‖(root a x : ℂ) * f (swell a x)‖ ^ 2 = _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- How a function changes when one size changes and the fields stay as they are. -/
noncomputable def way (i : I) (f : (I ⊕ K → ℝ) → ℂ) (y : I ⊕ K → ℝ) : ℂ := slope (Sum.inl i) f y + ∑ k, (a k i : ℂ) * (y (Sum.inr k) * slope (Sum.inr k) f y + f y / 2)

theorem pi_has {B : Type*} [Fintype B] {g : ℝ → B → ℝ} {g' : B → ℝ} {t : ℝ} (h : ∀ b, HasDerivAt (fun s => g s b) (g' b) t) : HasDerivAt g g' t := by
  have := hasFDerivAt_pi.mpr fun b => (h b).hasFDerivAt
  refine this.hasDerivAt.congr_deriv (funext fun b => ?_)
  simp

omit [Fintype K] in
theorem gain_step (k : K) (i : I) (x : I ⊕ K → ℝ) (s : ℝ) : gain a k (low (x + s • dir (Sum.inl i))) = gain a k (low x) + s * a k i := by
  have : low (x + s • dir (Sum.inl i)) = low x + s • dir i := funext fun j => by
    show x (Sum.inl j) + s * dir (Sum.inl i : I ⊕ K) (Sum.inl j) = x (Sum.inl j) + s * dir i j
    simp [dir_at]
  rw [this, gain_add, gain_smul, gain_dir]

omit [Fintype K] in
theorem gain_stay (k l : K) (x : I ⊕ K → ℝ) (s : ℝ) : gain a k (low (x + s • dir (Sum.inr l))) = gain a k (low x) := by
  congr 1; funext j
  show x (Sum.inl j) + s * dir (Sum.inr l : I ⊕ K) (Sum.inl j) = x (Sum.inl j)
  simp [dir_at]

omit [Fintype K] in
theorem gain_has (k : K) (i : I) (x : I ⊕ K → ℝ) : HasDerivAt (fun s : ℝ => gain a k (low (x + s • dir (Sum.inl i)))) (a k i) 0 := by
  simp only [gain_step]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a k i)).const_add (gain a k (low x))

theorem swell_low (i : I) (x : I ⊕ K → ℝ) : HasDerivAt (fun s : ℝ => swell a (x + s • dir (Sum.inl i))) (Sum.elim (fun i' => if i' = i then 1 else 0) fun k => a k i * swell a x (Sum.inr k)) 0 := by
  refine pi_has fun b => ?_
  rcases b with i' | k
  · have := coord (Sum.inl i') (Sum.inl i : I ⊕ K) x
    rw [dir_at] at this
    simp only [Sum.inl.injEq] at this
    exact this
  · have := (gain_has a k i x).exp.fun_mul (coord (Sum.inr k) (Sum.inl i : I ⊕ K) x)
    simp only [dir_at, reduceCtorEq, if_false, zero_smul, add_zero, mul_zero] at this
    refine this.congr_deriv ?_
    show _ = a k i * (Real.exp (gain a k (low x)) * x (Sum.inr k))
    ring

omit [Fintype K] in
theorem swell_high (k : K) (x : I ⊕ K → ℝ) (s : ℝ) : swell a (x + s • dir (Sum.inr k)) = swell a x + (s * Real.exp (gain a k (low x))) • dir (Sum.inr k) := funext fun b => by
  rcases b with i | l
  · show x (Sum.inl i) + s * dir (Sum.inr k : I ⊕ K) (Sum.inl i) = x (Sum.inl i) + _ * dir (Sum.inr k : I ⊕ K) (Sum.inl i)
    simp [dir_at]
  · show Real.exp (gain a l (low (x + s • dir (Sum.inr k)))) * (x (Sum.inr l) + s * dir (Sum.inr k : I ⊕ K) (Sum.inr l)) = Real.exp (gain a l (low x)) * x (Sum.inr l) + _ * dir (Sum.inr k : I ⊕ K) (Sum.inr l)
    rw [gain_stay]
    by_cases h : l = k
    · subst h; simp [dir_at]; ring
    · simp [dir_at, h]

theorem fit_low {f : (I ⊕ K → ℝ) → ℂ} (h : ContDiff ℝ 1 f) (i : I) (x : I ⊕ K → ℝ) : slope (Sum.inl i) (fit a f) x = fit a (way a i f) x := by
  have hd := h.differentiable le_rfl
  have r : HasDerivAt (fun s : ℝ => root a (x + s • dir (Sum.inl i))) (root a x * (1 / 2 * ∑ k, a k i)) 0 := by
    have := ((HasDerivAt.fun_sum (u := Finset.univ) fun k _ => gain_has a k i x).const_mul (1 / 2)).exp
    simp only [zero_smul, add_zero] at this
    exact this
  have g := (hd (swell a (x + (0 : ℝ) • dir (Sum.inl i)))).hasFDerivAt.comp_hasDerivAt 0 (swell_low a i x)
  have := r.ofReal_comp.fun_mul g
  simp only [Function.comp_apply, zero_smul, add_zero] at this
  refine (slope_of this).trans ?_
  unfold fit way
  have e : (Sum.elim (fun i' => if i' = i then 1 else 0) fun k => a k i * swell a x (Sum.inr k) : I ⊕ K → ℝ) = dir (Sum.inl i) + ∑ k, (a k i * swell a x (Sum.inr k)) • dir (Sum.inr k) := funext fun b => by
    rw [Pi.add_apply, Finset.sum_apply]
    rcases b with i' | l
    · simp [dir_at]
    · simp [dir_at]
  rw [e, map_add, map_sum, ← slope_at hd]
  simp only [map_smul, ← slope_at hd, Complex.real_smul]
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, add_comm (∑ _, _), add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by push_cast; ring

theorem fit_high {f : (I ⊕ K → ℝ) → ℂ} (h : ContDiff ℝ 1 f) (k : K) (x : I ⊕ K → ℝ) : slope (Sum.inr k) (fit a f) x = Real.exp (gain a k (low x)) * fit a (slope (Sum.inr k) f) x := by
  have hd := h.differentiable le_rfl
  have r : ∀ s : ℝ, root a (x + s • dir (Sum.inr k)) = root a x := fun s => by unfold root; simp only [gain_stay]
  have l : HasDerivAt (fun s : ℝ => s * Real.exp (gain a k (low x))) (Real.exp (gain a k (low x))) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const (Real.exp (gain a k (low x)))
  have g : HasDerivAt (fun s : ℝ => f (swell a x + s • dir (Sum.inr k))) (slope (Sum.inr k) f (swell a x)) (0 * Real.exp (gain a k (low x))) := by rw [zero_mul]; exact slopes hd _ _
  have := (g.scomp (0 : ℝ) l).const_mul (root a x : ℂ)
  rw [Complex.real_smul] at this
  refine (slope_of (this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))).trans ?_
  · show (root a _ : ℂ) * f _ = root a x * f _
    rw [r, swell_high]
  · unfold fit; ring

/-- The factors of all momenta. A field has `-1 / 2` over the square of its own factor. For a field without a direction this is one over the volume of its place. -/
noncomputable def all (P : I → I → (I → ℝ) → ℝ) : I ⊕ K → I ⊕ K → (I ⊕ K → ℝ) → ℝ
  | Sum.inl i, Sum.inl j => fun x => P i j (low x)
  | Sum.inr k, Sum.inr l => fun x => if k = l then -(1 / 2) * Real.exp (-2 * gain a k (low x)) else 0
  | _, _ => fun _ => 0

/-- The constraint for the fields times their factors. -/
noncomputable def law (P : I → I → (I → ℝ) → ℝ) (W : (I ⊕ K → ℝ) → ℝ) (f : (I ⊕ K → ℝ) → ℂ) (y : I ⊕ K → ℝ) : ℂ :=
  ∑ i, way a i (fun y => ∑ j, (P i j (low y) : ℂ) * way a j f y) y - 1 / 2 * ∑ k, slope (Sum.inr k) (slope (Sum.inr k) f) y + W y * f y

omit [DecidableEq I] [DecidableEq K] in
theorem low_smooth {m : WithTop ℕ∞} : ContDiff ℝ m (low : (I ⊕ K → ℝ) → I → ℝ) := contDiff_pi.mpr fun _ => contDiff_apply ℝ ℝ _

theorem way_smooth {f : (I ⊕ K → ℝ) → ℂ} {m : WithTop ℕ∞} (h : ContDiff ℝ (m + 1) f) (i : I) : ContDiff ℝ m (way a i f) := by
  refine (slope_smooth h _).add (ContDiff.sum fun k _ => ?_)
  exact contDiff_const.mul (((coe_smooth (contDiff_apply ℝ ℝ _)).mul (slope_smooth h _)).add ((h.of_le le_self_add).div_const _))

/-- **The constraint in both forms.** -/
theorem fit_flux {P : I → I → (I → ℝ) → ℝ} (sP : ∀ i j, ContDiff ℝ 1 (P i j)) {W Ŵ : (I ⊕ K → ℝ) → ℝ} (e : ∀ x, Ŵ x = W (swell a x)) {f : (I ⊕ K → ℝ) → ℂ} (h : ContDiff ℝ 2 f) (x : I ⊕ K → ℝ) :
    flux (all a P) Ŵ (fit a f) x = fit a (law a P W f) x := by
  have h1 : ContDiff ℝ 1 f := h.of_le one_le_two
  have a₁ : ∀ i, push (all a P) (fit a f) (Sum.inl i) = fit a (fun y => ∑ j, (P i j (low y) : ℂ) * way a j f y) := fun i => funext fun x => by
    unfold push
    rw [Fintype.sum_sum_type]
    simp only [all, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_congr rfl fun j _ => by rw [fit_low a h1 j x]]
    unfold fit
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [show low (swell a x) = low x from rfl]; ring
  have a₂ : ∀ k, push (all a P) (fit a f) (Sum.inr k) = fit a (fun y => -(1 / 2) * (Real.exp (-gain a k (low y)) : ℂ) * slope (Sum.inr k) f y) := fun k => funext fun x => by
    unfold push
    rw [Fintype.sum_sum_type]
    simp only [all, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single k (fun l _ n => by rw [if_neg (Ne.symm n), Complex.ofReal_zero, zero_mul]) (fun n => absurd (Finset.mem_univ k) n), if_pos rfl, fit_high a h1]
    unfold fit
    have q : Real.exp (-2 * gain a k (low x)) * Real.exp (gain a k (low x)) = Real.exp (-gain a k (low (swell a x))) := by
      rw [← Real.exp_add]; congr 1; show _ = -gain a k (low x); ring
    show _ = (root a x : ℂ) * (-(1 / 2) * (Real.exp (-gain a k (low (swell a x))) : ℂ) * slope (Sum.inr k) f (swell a x))
    rw [← q]; push_cast; ring
  have s₁ : ∀ i, ContDiff ℝ 1 fun y => ∑ j, (P i j (low y) : ℂ) * way a j f y := fun i => ContDiff.sum fun j _ => (coe_smooth ((sP i j).comp low_smooth)).mul (way_smooth a (m := 1) h j)
  have s₂ : ∀ k, ContDiff ℝ 1 fun y : I ⊕ K → ℝ => -(1 / 2) * (Real.exp (-gain a k (low y)) : ℂ) * slope (Sum.inr k) f y := fun k =>
    (contDiff_const.mul (coe_smooth (((gain_smooth a k).comp low_smooth).neg.exp))).mul (slope_smooth (m := 1) h _)
  have b₂ : ∀ k, slope (Sum.inr k) (push (all a P) (fit a f) (Sum.inr k)) x = fit a (fun y => -(1 / 2) * slope (Sum.inr k) (slope (Sum.inr k) f) y) x := fun k => by
    rw [a₂, fit_high a (s₂ k)]
    have d := (slopes ((slope_smooth (m := 1) h (Sum.inr k)).differentiable le_rfl) (Sum.inr k) (swell a x)).const_mul (-(1 / 2) * (Real.exp (-gain a k (low (swell a x))) : ℂ))
    unfold fit
    rw [slope_of (d.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp only [gain_stay]))]
    have q : Real.exp (gain a k (low x)) * Real.exp (-gain a k (low (swell a x))) = 1 := by
      rw [← Real.exp_add]; show Real.exp (_ + -gain a k (low x)) = 1; simp
    have q' : (Real.exp (gain a k (low x)) : ℂ) * (Real.exp (-gain a k (low (swell a x))) : ℂ) = 1 := by exact_mod_cast q
    linear_combination (-(1 / 2) * (root a x : ℂ) * slope (Sum.inr k) (slope (Sum.inr k) f) (swell a x)) * q'
  unfold flux
  rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun i _ => by rw [a₁, fit_low a (s₁ i)], Finset.sum_congr rfl fun k _ => b₂ k, e]
  unfold fit law
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]; ring

#print axioms same
#print axioms fits_norm
#print axioms fit_flux
end Rescale
