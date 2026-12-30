import TorusHelixRead

/-! # A spatial scalar reading along the helical family

The intermediate signed root is smooth and crosses zero. Its square
is minus the intrinsic scalar curvature at every point.
-/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Helix
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000

variable {s c : ℝ} {u : Atlas s c} {d : State} {z : Q}
  {A B : Tensor R} {x y : R}

def measure (y : Params) : ℝ :=
  (Real.exp (2*y.1)*(1-2*y.2.1.1)) *
    ((Real.exp (2*y.1)*(1+y.2.1.1))^2 - (Real.exp (2*y.1)*amplitude y)^2)
def factor (y : Params) := Real.exp (2*y.1) / Real.sqrt (2*measure y)
def signed (y : Params) := amplitude y * factor y

variable {y : Params}
theorem measure_pos (hd : Ball s u.t (lift y)) : 0 < measure y := det_pos (metric hd)

theorem factor_pos (hd : Ball s u.t (lift y)) : 0 < factor y :=
  div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (mul_pos zero_lt_two (measure_pos hd)))

theorem factor_smooth (hd : Ball s u.t (lift y)) : ContDiffAt ℝ 1 factor y := by
  have hx : 0 < 2*measure y := mul_pos zero_lt_two (measure_pos hd)
  have hm : ContDiffAt ℝ 1 (fun t => 2*measure t) y := by
    unfold measure amplitude; fun_prop
  exact ContDiffAt.div (by fun_prop) (hm.sqrt hx.ne') (Real.sqrt_pos.mpr hx).ne'

theorem signed_smooth (hd : Ball s u.t (lift y)) : ContDiffAt ℝ 1 signed y :=
  (show ContDiffAt ℝ 1 amplitude y by unfold amplitude; fun_prop).mul (factor_smooth hd)

theorem curvature_exact (hd : Ball s u.t (lift y)) (p : Point) :
    -eval p (g (u.z (lift y))).ric = (signed y)^2 := by
  rw [scalar_value (metric hd),eval_constField]
  change -(-(Real.exp (2*y.1)*amplitude y)^2 / (2*measure y)) = _
  rw [signed,factor,mul_pow,mul_pow,div_pow,Real.sq_sqrt (mul_pos zero_lt_two (measure_pos hd)).le]
  ring

def componentMap : Params →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.fst ℝ Plane Plane).comp
    (ContinuousLinearMap.snd ℝ ℝ (Plane × Plane)))

variable {p ε : ℝ} {Y : ℝ → Params}
theorem Trajectory.launch_rate (h : Trajectory u (kick s p) ε Y) :
    HasDerivAt (amplitude ∘ Y) (velocity u (kick s p)) 0 := by
  have hv := componentMap.hasFDerivAt.comp_hasDerivAt 0 (h.ode 0 h.start)
  rw [h.initial] at hv
  exact hv

theorem Trajectory.signed_rate (h : Trajectory u (kick s p) ε Y) :
    HasDerivAt (signed ∘ Y) (velocity u (kick s p) * factor (kick s p)) 0 := by
  have hd := ((factor_smooth (h.prepared 0 h.start).ball).differentiableAt le_rfl).comp 0
    (h.ode 0 h.start).differentiableAt
  have he := h.launch_rate.mul hd.hasDerivAt
  simp only [Function.comp_apply,h.initial,amplitude_kick,zero_mul,add_zero] at he
  exact he

#print axioms curvature_exact
#print axioms Trajectory.signed_rate

end ADM.Quantum.TorusAtlas.Helix
