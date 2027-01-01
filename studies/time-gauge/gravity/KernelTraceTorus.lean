import SplitTranslation

/-! # A positive point-evaluation estimate on the smooth three-torus

One integration by parts in each coordinate controls any point by
the eight mixed partials of order at most one in each coordinate.
Every integral uses the original uniform spatial measure.
-/
noncomputable section
namespace TorusSpace.KernelTrace
open MeasureTheory
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 160000

private abbrev T := 2 * Real.pi
private abbrev scale := (1 + T) / T

private theorem derivative_bound (t f g : ℝ) (h : t ∈ Set.Icc (0:ℝ) T) :
    f^2 + (t-T)*(2*f*g) ≤ (1+T) * (f^2+g^2) := by
  have a := mul_nonneg h.1 (add_nonneg (sq_nonneg f) (sq_nonneg g))
  have b := mul_nonneg (sub_nonneg.mpr h.2) (sq_nonneg (f+g))
  nlinarith only [a,b,sq_nonneg g]

private theorem trace_one (f g : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) :
    f 0 ^ 2 ≤ scale * ∫ t in (0:ℝ)..T, (f t ^ 2 + g t ^ 2) := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  let G := fun t => f t^2 + (t-T)*(2*f t*g t)
  have d (t : ℝ) : HasDerivAt (fun s => (s-T)*(f s)^2) (G t) t := by
    simpa [G] using ((hasDerivAt_id' t).sub_const T).mul ((hf t).pow 2)
  have cG : Continuous G := by unfold G; fun_prop
  have e : (∫ t in (0:ℝ)..T, G t) = T * f 0 ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
      (cG.intervalIntegrable 0 T)]
    ring
  have hc : Continuous (fun t => (1+T) * (f t^2+g t^2)) := by fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le
    (cG.intervalIntegrable 0 T) (hc.intervalIntegrable 0 T)
    (fun t ht => derivative_bound t (f t) (g t) ht)
  rw [e,intervalIntegral.integral_const_mul] at h
  unfold scale
  rw [div_mul_eq_mul_div,le_div_iff₀ Real.two_pi_pos,mul_comm]
  exact h

private def view : R →ₗ[ℝ] C(Point,ℝ) where
  toFun f := ⟨fun x => eval x f, (smooth f).continuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem view_apply (f : R) (x : Point) : view f x = eval x f := rfl

private theorem line_cont (i : Fin 3) (f : C(Point,ℝ)) (x : Point) :
    Continuous (fun t : ℝ => f (x + t • axis i)) := by fun_prop

private def sweep (i : Fin 3) : C(Point,ℝ) →ₗ[ℝ] C(Point,ℝ) where
  toFun f := ⟨fun x => ∫ t in (0:ℝ)..T, f (x + t • axis i),
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => f (x + t • axis i)) (by unfold Function.uncurry; fun_prop) 0 T⟩
  map_add' f g := by
    ext x
    exact intervalIntegral.integral_add ((line_cont i f x).intervalIntegrable _ _)
      ((line_cont i g x).intervalIntegrable _ _)
  map_smul' c f := by
    ext x
    exact intervalIntegral.integral_smul c (fun t : ℝ => f (x + t • axis i))

private def step (i : Fin 3) := scale • sweep i

private theorem step_mono (i : Fin 3) {f g : C(Point,ℝ)} (h : ∀ x, f x ≤ g x)
    (x : Point) : step i f x ≤ step i g x :=
  mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on Real.two_pi_pos.le
    ((line_cont i f x).intervalIntegrable _ _)
    ((line_cont i g x).intervalIntegrable _ _) (fun _ _ => h _))
    (show 0 ≤ scale by unfold scale T; positivity)

private theorem step_sq (i : Fin 3) (f : R) (x : Point) :
    eval x (f^2) ≤ step i (view (f^2 + (chart.d i f)^2)) x := by
  have h := trace_one _ _ (hasDerivAt_axis i f x) (line_cont i (view (chart.d i f)) x)
  change eval x (f ^ 2) ≤ scale * ∫ t in (0:ℝ)..T,
    eval (x + t • axis i) (f^2 + (chart.d i f)^2)
  simpa only [map_add,map_pow,zero_smul,add_zero] using h

abbrev Word := List (Fin 3)
private def extend (i : Fin 3) (s : List Word) : List Word :=
  s ++ s.map (List.cons i)

private def squares (s : List Word) (f : R) : R :=
  (s.map fun w => (Contact.partials w f)^2).sum

private theorem step_sum (i : Fin 3) (s : List Word) (f : R) (x : Point) :
    view (squares s f) x ≤ step i (view (squares (extend i s) f)) x := by
  induction s with
  | nil => simp [extend,squares]
  | cons w s ih =>
    have a : squares (w :: s) f = (Contact.partials w f)^2 + squares s f := by
      simp [squares]
    have b : squares (extend i (w::s)) f =
        ((Contact.partials w f)^2 + (chart.d i (Contact.partials w f))^2) +
          squares (extend i s) f := by
      simp only [squares,extend,List.map_append,List.map_cons,List.sum_append,
        List.sum_cons,Contact.partials,LinearMap.comp_apply,Derivation.coeFn_coe]
      abel
    rw [a,b,map_add,map_add,map_add,ContinuousMap.add_apply,ContinuousMap.add_apply]
    exact add_le_add (step_sq i _ x) ih

def words : List Word := extend 2 (extend 1 (extend 0 [[]]))

theorem words_eq :
    words = [[],[0],[1],[1,0],[2],[2,0],[2,1],[2,1,0]] := rfl

def traceConstant : ℝ := (1 + 2 * Real.pi)^3
theorem traceConstant_pos : 0 < traceConstant := by unfold traceConstant; positivity

private theorem sweep_apply (i : Fin 3) (f : C(Point,ℝ)) (x : Point) :
    sweep i f x = ∫ t in (0:ℝ)..T, f (x + t • axis i) := rfl

private theorem triple (f : R) (x : Point) :
    step 0 (step 1 (step 2 (view f))) x = traceConstant * avg f := by
  have e (a b c : ℝ) : ![a,b,c] + x = x + a • axis 0 + b • axis 1 + c • axis 2 := by
    funext k
    fin_cases k <;> simp [axis, add_comm]
  rw [← avg_translate x f,avg_apply]
  simp only [step, LinearMap.smul_apply,map_smul,ContinuousMap.smul_apply,smul_eq_mul,
    sweep_apply,view_apply,eval_translate,e]
  unfold traceConstant scale T
  ring

/-- The right side is a Hilbert quadratic functional of the field. -/
def mass (f : R) : ℝ :=
  (words.map fun w => avg ((Contact.partials w f)^2)).sum

theorem point_bound (f : R) (x : Point) :
    (eval x f)^2 ≤ traceConstant * mass f := by
  have a := step_sum 0 [[]] f x
  have b := step_mono 0 (step_sum 1 (extend 0 [[]]) f) x
  have c := step_mono 0 (step_mono 1 (step_sum 2 (extend 1 (extend 0 [[]])) f)) x
  have h := a.trans (b.trans c)
  rw [triple] at h
  simpa only [squares, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    Contact.partials,LinearMap.id_apply,view_apply,map_pow,map_list_sum,List.map_map,
    Function.comp_def,words,mass] using h

#print axioms words_eq
#print axioms point_bound
end TorusSpace.KernelTrace
