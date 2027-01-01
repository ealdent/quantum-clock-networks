import ElectricFields
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FinCases

/-!
# The smooth three-torus for the electric chart

Fields are all smooth real functions on the covering space ℝ³ with period
2π in each coordinate. Differentiation is the Fréchet derivative applied
to a coordinate vector. Line integrals below give both the mean and an
integral proof of commutation of the partial derivatives.
-/

noncomputable section
open scoped ContDiff
open MeasureTheory

namespace TorusSpace

abbrev Point := Fin 3 → ℝ

/-- The positive coordinate vector, with angles measured in radians. -/
def axis (i : Fin 3) : Point := fun j => if i = j then 1 else 0

/-- The full smooth periodic algebra, with pointwise operations. -/
def periodicAlgebra : Subalgebra ℝ (Point → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ ∀ i, Function.Periodic f ((2 * Real.pi) • axis i)}
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, fun i => (hf.2 i).add (hg.2 i)⟩
  mul_mem' := fun hf hg => ⟨hf.1.mul hg.1, fun i => (hf.2 i).mul (hg.2 i)⟩
  algebraMap_mem' := fun _ => ⟨contDiff_const, fun _ _ => rfl⟩

abbrev R : Type := ↥periodicAlgebra

def eval (x : Point) : R →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ (fun _ : Point => ℝ) x).comp periodicAlgebra.val

@[ext] theorem eval_ext {f g : R} (h : ∀ x, eval x f = eval x g) : f = g :=
  Subtype.ext (funext h)

theorem smooth (f : R) : ContDiff ℝ ∞ (fun x => eval x f) := f.property.1

theorem periodic (f : R) (i : Fin 3) :
    Function.Periodic (fun x => eval x f) ((2 * Real.pi) • axis i) := f.property.2 i

/-- A nowhere vanishing field has a smooth periodic reciprocal. -/
def reciprocal (f : R) (h : ∀ x, eval x f ≠ 0) : R :=
  ⟨fun x => (eval x f)⁻¹, (smooth f).inv h, fun i x => congrArg Inv.inv (periodic f i x)⟩

@[simp] theorem reciprocal_eval (f : R) (h : ∀ x, eval x f ≠ 0) (x : Point) :
    eval x (reciprocal f h) = (eval x f)⁻¹ := rfl

@[simp] theorem mul_reciprocal (f : R) (h : ∀ x, eval x f ≠ 0) :
    f * reciprocal f h = 1 := by
  apply eval_ext
  intro x
  rw [map_mul, reciprocal_eval, mul_inv_cancel₀ (h x), map_one]

private theorem diff (f : R) : Differentiable ℝ f.val :=
  (contDiff_infty_iff_fderiv.mp f.property.1).1

private def partialMap (i : Fin 3) : R →ₗ[ℝ] R where
  toFun f := ⟨fun x => fderiv ℝ f.val x (axis i), by
    refine ⟨(contDiff_infty_iff_fderiv.mp f.property.1).2.clm_apply contDiff_const, ?_⟩
    intro j x
    have h : (fun y => f.val (y + (2 * Real.pi) • axis j)) = f.val :=
      funext (f.property.2 j)
    change fderiv ℝ f.val (x + (2 * Real.pi) • axis j) (axis i) = _
    rw [← fderiv_comp_add_right, h]⟩
  map_add' f g := by
    apply eval_ext
    intro x
    change fderiv ℝ (f.val + g.val) x (axis i) =
      fderiv ℝ f.val x (axis i) + fderiv ℝ g.val x (axis i)
    rw [fderiv_add (diff f x) (diff g x)]
    rfl
  map_smul' r f := by
    apply eval_ext
    intro x
    change fderiv ℝ (r • f.val) x (axis i) = r • fderiv ℝ f.val x (axis i)
    rw [fderiv_const_smul (diff f x)]
    rfl

private def D (i : Fin 3) : Derivation ℝ R R :=
  Derivation.mk' (partialMap i) fun f g => by
    apply eval_ext
    intro x
    change fderiv ℝ (f.val * g.val) x (axis i) =
      f.val x * fderiv ℝ g.val x (axis i) + g.val x * fderiv ℝ f.val x (axis i)
    rw [fderiv_mul (diff f x) (diff g x)]
    rfl

private theorem along (f : R) (i : Fin 3) (x : Point) (t : ℝ) :
    HasDerivAt (fun u : ℝ => eval (x + u • axis i) f) (eval (x + t • axis i) (D i f)) t := by
  have h : HasDerivAt (fun u : ℝ => x + u • axis i) (axis i) t := by
    simpa using ((hasDerivAt_id' t).smul_const (axis i)).const_add x
  exact (diff f _).hasFDerivAt.comp_hasDerivAt t h

/-! Integration along coordinate segments. The endpoints may have
either sign. Keeping them variable will let us recover a continuous
function by differentiating its primitive at zero. -/

private def view : R →ₗ[ℝ] C(Point, ℝ) where
  toFun f := ⟨fun x => eval x f, (smooth f).continuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem line_continuous (f : C(Point, ℝ)) (i : Fin 3) (x : Point) :
    Continuous (fun t : ℝ => f (x + t • axis i)) := by fun_prop

private def segment (i : Fin 3) (a : ℝ) : C(Point, ℝ) →ₗ[ℝ] C(Point, ℝ) where
  toFun f := ⟨fun x => ∫ t in (0:ℝ)..a, f (x + t • axis i),
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => f (x + t • axis i)) (by unfold Function.uncurry; fun_prop) 0 a⟩
  map_add' f g := by
    ext x
    exact intervalIntegral.integral_add ((line_continuous f i x).intervalIntegrable 0 a)
      ((line_continuous g i x).intervalIntegrable 0 a)
  map_smul' r f := by
    ext x
    exact intervalIntegral.integral_smul r (fun t : ℝ => f (x + t • axis i))

private theorem segment_apply (i : Fin 3) (a : ℝ) (f : C(Point, ℝ)) (x : Point) :
    segment i a f x = ∫ t in (0:ℝ)..a, f (x + t • axis i) := rfl

private theorem swap_integrals {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) (a b : ℝ) :
    (∫ t in (0:ℝ)..a, ∫ u in (0:ℝ)..b, g t u) =
      ∫ u in (0:ℝ)..b, ∫ t in (0:ℝ)..a, g t u := by
  have h : Integrable (Function.uncurry g)
      ((volume.restrict (Set.uIoc 0 a)).prod (volume.restrict (Set.uIoc 0 b))) := by
    rw [Measure.prod_restrict]
    exact (hg.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc _ 0 b volume,
    intervalIntegral.integral_smul]
  rw [intervalIntegral_integral_swap h]

private theorem segment_comm (i : Fin 3) (a : ℝ) (j : Fin 3) (b : ℝ) (f : C(Point, ℝ)) :
    segment i a (segment j b f) = segment j b (segment i a f) := by
  ext x
  simp only [segment_apply]
  rw [swap_integrals (g := fun t u => f (x + t • axis i + u • axis j))
    (by unfold Function.uncurry; fun_prop)]
  simp_rw [add_right_comm x (_ • axis i) (_ • axis j)]

private theorem segment_ext (i : Fin 3) {f g : C(Point, ℝ)}
    (h : ∀ a, segment i a f = segment i a g) : f = g := by
  ext x
  have he : (fun a => ∫ t in (0:ℝ)..a, f (x + t • axis i)) =
      (fun a => ∫ t in (0:ℝ)..a, g (x + t • axis i)) :=
    funext fun a => DFunLike.congr_fun (h a) x
  have hd := congrArg (fun k : ℝ → ℝ => deriv k 0) he
  simpa only [Continuous.deriv_integral _ (line_continuous f i x),
    Continuous.deriv_integral _ (line_continuous g i x), zero_smul, add_zero] using hd

private theorem segment_D (i : Fin 3) (a : ℝ) (f : R) (x : Point) :
    segment i a (view (D i f)) x = eval (x + a • axis i) f - eval x f := by
  simpa only [zero_smul, add_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => along f i x t)
      ((line_continuous (view (D i f)) i x).intervalIntegrable 0 a)

/-! Both orders of mixed differentiation give the same rectangular
increment after integration. Twice applying the fundamental theorem to
the free endpoints then gives equality pointwise. -/

private theorem rectangle (i : Fin 3) (a : ℝ) (j : Fin 3) (b : ℝ) (f : R) (x : Point) :
    segment i a (segment j b (view (D j (D i f)))) x =
      (eval (x + b • axis j + a • axis i) f - eval (x + b • axis j) f) -
        (eval (x + a • axis i) f - eval x f) := by
  rw [segment_apply]
  simp_rw [segment_D, add_right_comm x (_ • axis i) (b • axis j)]
  refine (intervalIntegral.integral_sub (μ := volume)
    ((line_continuous (view (D i f)) i (x + b • axis j)).intervalIntegrable 0 a)
    ((line_continuous (view (D i f)) i x).intervalIntegrable 0 a)).trans ?_
  exact congrArg₂ (· - ·) (segment_D i a f (x + b • axis j)) (segment_D i a f x)

private theorem commute_D (i j : Fin 3) (f : R) : D i (D j f) = D j (D i f) := by
  have h : view (D i (D j f)) = view (D j (D i f)) := by
    apply segment_ext i
    intro a
    apply segment_ext j
    intro b
    ext x
    rw [← segment_comm i a j b (view (D j (D i f))), rectangle, rectangle,
      add_right_comm x (a • axis i) (b • axis j)]
    ring
  exact eval_ext fun x => DFunLike.congr_fun h x

/-- The ordinary commuting coordinate derivations on the smooth torus. -/
def chart : Electric.Chart (Fin 3) R where
  d := D
  commute := commute_D

theorem d_eval (i : Fin 3) (f : R) (x : Point) :
    eval x (chart.d i f) = fderiv ℝ (fun y => eval y f) x (axis i) := rfl

theorem hasDerivAt_axis (i : Fin 3) (f : R) (x : Point) (t : ℝ) :
    HasDerivAt (fun u : ℝ => eval (x + u • axis i) f)
      (eval (x + t • axis i) (chart.d i f)) t :=
  along f i x t

/-- The coordinate sine in radians. -/
def sn (i : Fin 3) : R := ⟨fun x => Real.sin (x i), (contDiff_apply ℝ ℝ i).sin, by
  intro j x
  by_cases h : j = i <;> simp [axis, h, Real.sin_add_two_pi]⟩

/-- The coordinate cosine in radians. -/
def cs (i : Fin 3) : R := ⟨fun x => Real.cos (x i), (contDiff_apply ℝ ℝ i).cos, by
  intro j x
  by_cases h : j = i <;> simp [axis, h, Real.cos_add_two_pi]⟩

@[simp] theorem sn_eval (i : Fin 3) (x : Point) : eval x (sn i) = Real.sin (x i) := rfl

@[simp] theorem cs_eval (i : Fin 3) (x : Point) : eval x (cs i) = Real.cos (x i) := rfl

theorem d_sn (i j : Fin 3) : chart.d i (sn j) = if i = j then cs j else 0 := by
  apply eval_ext
  intro x
  rw [d_eval]
  simp only [sn_eval, (hasFDerivAt_apply (𝕜 := ℝ) j x).sin.fderiv]
  by_cases h : i = j <;> simp [axis, h]

theorem d_cs (i j : Fin 3) : chart.d i (cs j) = if i = j then -sn j else 0 := by
  apply eval_ext
  intro x
  rw [d_eval]
  simp only [cs_eval, (hasFDerivAt_apply (𝕜 := ℝ) j x).cos.fderiv]
  by_cases h : i = j <;> simp [axis, h]

theorem circle (i : Fin 3) : sn i ^ 2 + cs i ^ 2 = 1 := by
  apply eval_ext
  intro x
  rw [map_add, map_pow, map_pow, sn_eval, cs_eval, Real.sin_sq_add_cos_sq, map_one]

/-! Average over a full coordinate cell. -/

private abbrev period := 2 * Real.pi

private def cell (f : R) : C(Point, ℝ) :=
  segment 0 period (segment 1 period (segment 2 period (view f)))

/-- The normalized integral on the three-torus, evaluated on the cell
starting at zero. -/
def avg : R →ₗ[ℝ] ℝ where
  toFun f := cell f 0 / period ^ 3
  map_add' f g := by simp [cell, map_add, add_div]
  map_smul' r f := by simp [cell, map_smul, mul_div_assoc]

/-- An explicit iterated integral for the mean. -/
theorem avg_apply (f : R) :
    avg f =
      (∫ a in (0:ℝ)..2 * Real.pi, ∫ b in (0:ℝ)..2 * Real.pi, ∫ c in (0:ℝ)..2 * Real.pi,
        eval ![a, b, c] f) / (2 * Real.pi) ^ 3 := by
  have coords (a b c : ℝ) :
      (0 : Point) + a • axis 0 + b • axis 1 + c • axis 2 = ![a, b, c] := by
    funext k
    fin_cases k <;> simp [axis]
  change cell f 0 / period ^ 3 = _
  simp only [cell, segment_apply, coords]
  rfl

theorem avg_one : avg 1 = 1 := by
  rw [avg_apply]
  simp only [map_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  rw [← mul_assoc, ← pow_two, ← pow_succ]
  exact div_self (pow_ne_zero _ Real.two_pi_pos.ne')

private theorem segment_pos (i : Fin 3) {f : C(Point, ℝ)} (hf : ∀ x, 0 < f x) (x : Point) :
    0 < segment i period f x :=
  intervalIntegral.integral_pos Real.two_pi_pos (line_continuous f i x).continuousOn
    (fun _ _ => (hf _).le) ⟨0, Set.left_mem_Icc.mpr Real.two_pi_pos.le, hf _⟩

theorem avg_pos (f : R) (hf : ∀ x, 0 < eval x f) : 0 < avg f :=
  div_pos (segment_pos 0 (segment_pos 1 (segment_pos 2 (f := view f) hf)) 0)
    (pow_pos Real.two_pi_pos 3)

private theorem period_derivative (i : Fin 3) (f : R) :
    segment i period (view (D i f)) = 0 := by
  ext x
  rw [segment_D, ContinuousMap.zero_apply]
  exact sub_eq_zero.mpr (periodic f i x)

/-- A total derivative integrates to zero. Move its coordinate integral
innermost by Fubini, then cancel the periodic endpoint values. -/
theorem stokes (i : Fin 3) (f : R) : avg (chart.d i f) = 0 := by
  have h : cell (D i f) = 0 := by
    unfold cell
    have cases_i : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases cases_i with rfl | rfl | rfl
    · rw [segment_comm 0 period 1 period, segment_comm 0 period 2 period,
        period_derivative, map_zero, map_zero]
    · rw [segment_comm 1 period 2 period, period_derivative, map_zero, map_zero]
    · rw [period_derivative, map_zero, map_zero]
  change cell (D i f) 0 / period ^ 3 = 0
  rw [h, ContinuousMap.zero_apply, zero_div]

#print axioms chart
#print axioms d_eval
#print axioms hasDerivAt_axis
#print axioms eval_ext
#print axioms mul_reciprocal
#print axioms d_sn
#print axioms d_cs
#print axioms circle
#print axioms avg_apply
#print axioms avg_one
#print axioms avg_pos
#print axioms stokes

end TorusSpace
