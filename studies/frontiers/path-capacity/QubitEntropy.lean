import Frontiers.path_capacity.extensions.QubitRatio

/-! Entropy of a qubit as a function of four times its determinant is
increasing and concave. As a function of twice the square root of the
determinant it is convex. Both statements include the endpoints. -/
namespace PathQubit
open Set Real
noncomputable section

def rad (s : ℝ) := Real.sqrt (1-s)
def ent (s : ℝ) := binEntropy ((1-rad s)/2)
def curve (w : ℝ) := ent (w^2)

variable {x y : ℝ}

theorem rad_in (h : x ∈ Ioo (0:ℝ) 1) : rad x ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨a,b⟩ := h
  exact ⟨sqrt_pos.mpr (by linarith),
    (sqrt_lt_sqrt (by linarith) (by linarith : 1-x < 1)).trans_eq sqrt_one⟩

theorem rad_anti : Antitone rad := fun _ _ h => sqrt_le_sqrt (sub_le_sub_left h _)

theorem d_ent (h : x ∈ Ioo (0:ℝ) 1) : HasDerivAt ent (slope (rad x)) x := by
  obtain ⟨a,b⟩ := rad_in h
  have u : 0 < 1-x := sub_pos.mpr h.2
  have e : HasDerivAt rad (-1/(2*rad x)) x :=
    ((hasDerivAt_id' x).const_sub 1).sqrt u.ne'
  have t : (1-rad x)/2 ≠ 0 := by linarith
  have w : (1-rad x)/2 ≠ 1 := by linarith
  have m := (Real.hasDerivAt_binEntropy t w).comp x ((e.const_sub 1).div_const 2)
  convert m using 1
  dsimp only
  rw [show 1-(1-rad x)/2=(1+rad x)/2 by ring,
    log_div (by linarith) (by norm_num),log_div (by linarith) (by norm_num),slope,ratio]
  field_simp
  ring

theorem sq_in (h : x ∈ Ioo (0:ℝ) 1) : x^2 ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨a,b⟩ := h
  exact ⟨by positivity,by nlinarith⟩

theorem d_curve (h : x ∈ Ioo (0:ℝ) 1) : HasDerivAt curve (rate (rad (x^2))) x := by
  have z := sq_in h
  have u := (rad_in z).1
  have e := (d_ent z).comp (h:=fun y : ℝ => y^2) x ((hasDerivAt_id' x).fun_pow 2)
  have t : Real.sqrt (1-rad (x^2)^2) = x := by
    rw [rad,sq_sqrt (sub_nonneg.mpr z.2.le),sub_sub_cancel,sqrt_sq h.1.le]
  convert e using 1
  norm_num [rate,t,slope]
  ring

theorem ent_cont : Continuous ent := by
  unfold ent rad
  fun_prop

theorem rad_strict : StrictAntiOn rad (Icc 0 1) := by
  intro x _ y hy h
  exact Real.sqrt_lt_sqrt (sub_nonneg.mpr hy.2) (by linarith)

theorem ent_concave : StrictConcaveOn ℝ (Icc 0 1) ent := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _) ent_cont.continuousOn
  · rw [interior_Icc]
    intro x hx y hy h
    rw [(d_ent hx).deriv,(d_ent hy).deriv]
    exact slope_strict (rad_in hy) (rad_in hx) (rad_strict (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) h)

theorem curve_convex : ConvexOn ℝ (Icc 0 1) curve := by
  have c : Continuous curve := ent_cont.comp (continuous_id.pow 2)
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) c.continuousOn
  · rw [interior_Icc]
    exact fun _ h => (d_curve h).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy h
    rw [(d_curve hx).deriv,(d_curve hy).deriv]
    exact rate_anti (rad_in (sq_in hy)) (rad_in (sq_in hx))
      (rad_anti (pow_le_pow_left₀ hx.1.le h 2))

theorem ent_strict : StrictMonoOn ent (Icc 0 1) := by
  have p (x : ℝ) (h : x ∈ Icc (0:ℝ) 1) : (1-rad x)/2 ∈ Icc (0:ℝ) 2⁻¹ := by
    have n : 0 ≤ rad x := sqrt_nonneg _
    have m : rad x ≤ 1 := sqrt_le_one.mpr (by linarith [h.1])
    constructor <;> norm_num <;> linarith
  intro x a y b h
  exact binEntropy_strictMonoOn (p x a) (p y b) (by linarith [rad_strict a b h])

theorem ent_zero : ent 0 = 0 := by simp [ent,rad]

end
end PathQubit
