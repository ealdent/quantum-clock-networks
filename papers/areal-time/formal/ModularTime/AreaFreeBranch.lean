import ModularTime.AreaFreeInverse
import ModularTime.AreaWindowAction

/-! A global trajectory saturating the angular speed estimate.
The logarithmic coordinate is used to keep the constructed branch
strictly positive at every finite time. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set MeasureTheory
set_option maxHeartbeats 1650000
variable {c r k t : ℝ}

theorem toll_min (hc : 0 ≤ c) (hr : r ∈ Ico (0:ℝ) 1) : 1/2 ≤ toll c r := by
  have h := Real.sqrt_le_sqrt (le_add_of_nonneg_right (a:=(1:ℝ))
    (div_nonneg (mul_nonneg hc hr.1) (sub_pos.mpr hr.2).le))
  rw [Real.sqrt_one] at h
  exact div_le_div_of_nonneg_right h (by norm_num)

structure Branch (c r k : ℝ) (p : ℝ → ℝ) : Prop where
  start : p 0 = r
  prob : ∀ x ≥ 0, p x ∈ Ioc 0 r
  dp : ∀ x ≥ 0, HasDerivAt p (-k*p x/toll c (p x)) x

theorem make_branch (hc : 0 ≤ c) (hr : r ∈ Ioc (0:ℝ) (1/2)) (hk : 0 < k) :
    ∃ p, Branch c r k p := by
  let J (x : ℝ) := min (3/4) (r*exp (-x))
  let H (x : ℝ) := ∫ y in (0:ℝ)..x, toll c (J y)
  have hj (x : ℝ) : J x ∈ Ico (0:ℝ) 1 :=
    ⟨le_min (by norm_num) (mul_nonneg hr.1.le (exp_pos _).le),lt_of_le_of_lt
      (min_le_left _ _) (by norm_num)⟩
  have hd : Continuous (fun y => toll c (J y)) := continuous_iff_continuousAt.mpr
    (fun x => (toll_cont c (hj x).2).comp (show ContinuousAt J x by unfold J; fun_prop))
  have hi (x : ℝ) : HasDerivAt H (toll c (J x)) x :=
    intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable _ _)
      hd.stronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt
  obtain ⟨G,h0,hp,hg⟩ := inverse_path (h:=fun y => toll c (J y))
    (show H 0 = 0 by simp [H]) hi (fun x => toll_min hc (hj x))
  let p (x : ℝ) := r*exp (-G (k*x))
  have he (x : ℝ) (hx : 0 ≤ x) : p x ∈ Ioc 0 r :=
    ⟨mul_pos hr.1 (exp_pos _),mul_le_of_le_one_right hr.1.le
      (exp_le_one_iff.mpr (neg_nonpos.mpr (hp _ (mul_nonneg hk.le hx))))⟩
  refine ⟨p,⟨by simp [p,h0],he,?_⟩⟩
  intro x hx
  have h1 : J (G (k*x)) = p x := min_eq_right
    ((he _ hx).2.trans (hr.2.trans (by norm_num)))
  have h2 := hg (k*x)
  rw [h1] at h2
  have h3 : HasDerivAt (fun y => k*y) k x := by simpa using (hasDerivAt_id' x).const_mul k
  convert ((h2.comp x h3).neg.exp.const_mul r) using 1
  simp only [Function.comp_apply,Pi.neg_apply,p]
  ring

theorem Branch.cost {p : ℝ → ℝ} (h : Branch c r k p) (hc : 0 ≤ c) (hr : r ≤ 1/2)
    (ht : 0 ≤ t) :
    k*mass t (fun x => √(p x)) = action c r-action c (p t) := by
  have hm (x : ℝ) (hx : 0 ≤ x) : p x ∈ Ico (0:ℝ) 1 := by
    have h1 := h.prob _ hx
    exact ⟨h1.1.le,by linarith only [hr,h1.2]⟩
  have hi : ContinuousOn p (Icc 0 t) := continuousOn_of_forall_continuousAt
    (fun x hx => (h.dp x hx.1).continuousAt)
  have hd (x : ℝ) (hx : x ∈ Icc 0 t) :
      HasDerivAt (fun y => action c (p y)) (-k*p x) x := by
    have hh := (toll_min hc (hm x hx.1))
    have hp : 0 < toll c (p x) := by linarith only [hh]
    convert (action_deriv c (hm x hx.1)).comp x (h.dp x hx.1) using 1
    field_simp
  have ha := (of_derivative (T:=t) (f:=fun x => -k*p x) (continuousOn_const.mul hi) hd).2
    t (right_mem_Icc.mpr ht)
  dsimp only at ha
  rw [h.start,integral_const_mul] at ha
  have he : mass t (fun x => √(p x)) = ∫ x in Ioc 0 t, p x :=
    setIntegral_congr_fun measurableSet_Ioc (fun x hx => Real.sq_sqrt (hm x hx.1.le).1)
  rw [he]
  linarith only [ha]

end ModularTime.Gowdy.Window
