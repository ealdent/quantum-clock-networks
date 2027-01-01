import TurningFrame
import PeriodCriterion
import Mathlib.Analysis.Calculus.MeanValue

/-! A family of exact integral curves of the full field generator.
The lapse is chosen to make the first reading the parameter. -/
noncomputable section
open FieldTest Electric

namespace FieldTest
variable {X V : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup V] [Module ℝ V]

theorem Expr.curve (P : Expr X X) (a : Expr X V) (c : ℝ → X)
    (h : Plot X c (P.ev (c 0))) :
    Plot V (fun s => a.ev (c s)) ((P.along a).ev (c 0)) := by
  induction a with
  | var => exact h
  | const v => exact Plot.const v
  | add _ _ ih ik => exact ih.add ik
  | lin A _ ih => exact ih.linear A
  | bil B _ _ ih ik => exact ih.product ik B

theorem wave_curve (P : Expr X X) (p : Wave X) (c : ℝ → X) (t : ℝ)
    (h : Plot X (fun s => c (t + s)) (P.ev (c t))) :
    HasDerivAt (fun r => p.val (c r)) ((act P p).val (c t)) t := by
  obtain ⟨a,ha⟩ := p.property
  have hp : p = test a := Subtype.ext ha.symm
  rw [hp, act_test]
  have hx := (Expr.curve P a (fun s => c (t+s)) (by simpa using h)).derivative
  simp only [add_zero] at hx
  have hc := (hasDerivAt_id t).sub_const t
  have hy := hx.scomp_of_eq t hc (by simp)
  simpa [Function.comp_def, test] using hy
end FieldTest

namespace TorusSpace.Turning
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

def fixed : Periods := periods (frame 0 0)

theorem fixed_periods (a b : ℝ) : periods (frame a b) = fixed := by
  have h : chart.ExactFrame (frame a b - frame 0 0) := by
    have z : chart.Exact 0 := (LinearMap.range chart.rot).zero_mem
    simp only [frame, Electric.Chart.ExactFrame, Prod.fst_sub, Prod.snd_sub,
      zero_smul]
    erw [sub_zero (a • A), sub_zero (b • B), sub_self D]
    exact ⟨(LinearMap.range chart.rot).smul_mem a A_exact,
      (LinearMap.range chart.rot).smul_mem b B_exact, z⟩
  have h' := unchanged (frame 0 0) _ h 1
  erw [one_smul, add_sub_cancel (frame 0 0) (frame a b)] at h'
  exact h'

theorem fixed_matrix : fixed = Matrix.of (fun i j => if i = 2 ∧ j = 2 then 1 else 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fixed, frame, periods, Z, avg_one]

def rad (t : ℝ) := Real.sqrt (2*t)
def path (d t : ℝ) := frame (rad t) (rad (t+d))
def speed (d t : ℝ) := (rad t * rad (t+d))⁻¹
def live (d t : ℝ) : Prop := 0 < t ∧ 0 < t + d

variable {d t : ℝ}

theorem rad_pos (ht : 0 < t) : 0 < rad t := Real.sqrt_pos.mpr (by positivity)

theorem rad_square (ht : 0 < t) : (rad t)^2 = 2*t := Real.sq_sqrt (by positivity)

theorem readings (h : live d t) :
    (integral.clock first).ev (path d t) = t ∧
    (integral.clock second).ev (path d t) = t + d ∧
    (integral.offset first second).ev (path d t) = d := by
  rw [integral.offset_ev, path, reading_first, reading_second, rad_square h.1, rad_square h.2]
  constructor
  · ring
  constructor <;> ring

theorem regular_path (h : live d t) :
    regular (path d t) ∧ 0 < speed d t ∧ integral.rate (scalar (speed d t)) (path d t) = 1 := by
  have hp := mul_pos (rad_pos h.1) (rad_pos h.2)
  refine ⟨fun x => ?_, inv_pos.mpr hp, ?_⟩
  · rw [path, det, eval_scalar]
    exact hp.ne'
  change avg (scalar _ * chart.det (frame _ _)) = 1
  rw [det, scalar, scalar, ← map_mul, speed, inv_mul_cancel₀ hp.ne', map_one, avg_one]

theorem rad_deriv (ht : 0 < t) : HasDerivAt rad (rad t)⁻¹ t := by
  have h := ((hasDerivAt_id t).const_mul (2:ℝ)).sqrt (by dsimp; positivity)
  convert h using 1
  dsimp [rad]
  ring

private theorem velocity (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (chart.normal (scalar ((a*b)⁻¹))).ev (frame a b) = (a⁻¹ • A, b⁻¹ • B, 0) := by
  rw [constant_lapse, show (a*b)⁻¹*b = a⁻¹ by field_simp,
    show (a*b)⁻¹*a = b⁻¹ by field_simp]

theorem integral_curve (h : live d t) :
    Plot chart.Triad (fun s => path d (t + s)) ((chart.normal (scalar (speed d t))).ev (path d t)) := by
  rw [path, speed, velocity _ _ (rad_pos h.1) (rad_pos h.2)]
  have ht := (hasDerivAt_id (0 : ℝ)).const_add t
  have ha : HasDerivAt (fun s => rad (t+s)) (rad t)⁻¹ 0 := by
    simpa [Function.comp_def] using
      (show HasDerivAt rad (rad t)⁻¹ (t + id 0) by simpa using rad_deriv h.1).comp 0 ht
  have hb : HasDerivAt (fun s => rad (t+s+d)) (rad (t+d))⁻¹ 0 := by
    simpa [Function.comp_def] using
      (show HasDerivAt rad (rad (t+d))⁻¹ (t + id 0 + d) by simpa using rad_deriv h.2).comp 0
        (ht.add_const d)
  have w := ((Plot.simple ha ((A,0,0) : chart.Triad)).add
    (Plot.simple hb ((0,B,0) : chart.Triad))).add (Plot.const ((0,0,D) : chart.Triad))
  simpa only [path, frame, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add] using w

theorem path_deriv (p : Wave chart.Triad) (h : live d t) :
    HasDerivAt (fun r => p.val (path d r))
      ((act (chart.normal (scalar (speed d t))) p).val (path d t)) t :=
  wave_curve _ _ _ _ (integral_curve h)

theorem live_iff : live d t ↔ t ∈ Set.Ioi (max 0 (-d)) := by
  rw [Set.mem_Ioi, max_lt_iff, live]
  constructor <;> intro h <;> exact ⟨h.1, by linarith [h.2]⟩

/-- No solution can acquire a new value by moving along the arbitrary
normal deformation, even though both clock readings change. -/
theorem same_state (p : Wave chart.Triad)
    (sol : ∀ e, periods e = fixed → regular e → ∀ f, (momentum (chart.normal f) p).val e = 0)
    {s : ℝ} (hs : live d s) (ht : live d t) :
    p.val (path d s) = p.val (path d t) := by
  have hv (r : ℝ) (hr : r ∈ Set.Ioi (max 0 (-d))) :
      HasDerivAt (fun u => p.val (path d u)) 0 r := by
    have h := live_iff.mpr hr
    have hz := sol (path d r) (fixed_periods _ _) (regular_path h).1 (scalar (speed d r))
    change -Complex.I * (act (chart.normal _) p).val _ = 0 at hz
    rw [← (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)]
    exact path_deriv p h
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi _).isPreconnected
    (fun r hr => (hv r hr).differentiableAt.differentiableWithinAt) (fun {r} hr => (hv r hr).deriv)
    (live_iff.mp hs) (live_iff.mp ht)

#print axioms fixed_periods
#print axioms fixed_matrix
#print axioms readings
#print axioms regular_path
#print axioms integral_curve
#print axioms path_deriv
#print axioms same_state
end TorusSpace.Turning
