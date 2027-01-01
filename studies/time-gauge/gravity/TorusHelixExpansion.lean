import TorusHelixCutoff

/-! # The initial homogeneous correction and the nonlinear lapse -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Helix
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000

variable {s c : ℝ} {u : Atlas s c} {d : State} {z : Q}
  {A B : Tensor R} {x y : R}

open LatticeLift (pair_rate)
open TorusMetric (drift bend)
open LatticeChart (delta_trace)
variable {y : Params} {p r : ℝ}

theorem Prepared.isotropic (h : Prepared u y) :
    ∃ r : ℝ, u.Z (lift y) = r • (delta : Tensor R) := by
  have hp := h.shifted
  rw [Atlas.P] at hp
  have hk : Shape (u.K (lift y)) := ⟨_,_,_,free_momentum h.ball⟩
  have hz := hp.sub (hk.scale (Real.exp (-(2*(lift y).1))))
  rw [add_sub_cancel_left] at hz
  obtain ⟨k,a,b,he⟩ := hz
  have ht (x : Coord) : avg (pair (frame x) (screw k a b)) = 0 := by
    rw [← he]
    exact (u.complement _).cut _ (frame_free x).sym (frame_free x).trace (frame_free x).div
  have h₁ := ht anisotropy
  have h₂ := ht oscillation
  rw [frame_anisotropy,screw_pair,mean_const] at h₁
  rw [frame_oscillation,screw_pair,mean_const] at h₂
  have hb : b = 0 := by linarith only [h₂]
  have ha : a = k := by linarith only [h₁]
  exact ⟨k,by rw [he,ha,hb,← screw_delta,screw_scale,mul_one,mul_zero]⟩

theorem trace_quadratic (hd : Ball s u.t (lift (kick s p)))
    (hz : u.Z (lift (kick s p)) = r • (delta : Tensor R)) :
    3*c*r = Real.exp (-s)*(4*(Real.exp (-(2*s))*p)^2 - 3*r^2) := by
  have hs := u.scalar hd
  rw [Atlas.P,hz] at hs
  have he := traceEquation_eval hd r 0
  rw [lift_apply] at hs he
  rw [hs,map_zero] at he
  simp [traceEquation,kick,equation,traceTerm,kinetic] at he
  have hc := u.branch
  field_simp at he
  linarith only [he]

#print axioms Prepared.isotropic
#print axioms trace_quadratic

theorem lapse_eq (h : Prepared u (kick s p))
    (hz : u.Z (lift (kick s p)) = r • (delta : Tensor R))
    (b : Gauge u) (x : Point) :
    (c + 2*Real.exp (-s)*r) * eval x (b.N (lift (kick s p))) = -4 := by
  let d := lift (kick s p)
  have hx : u.X d = 0 := by
    rw [u.X_eq h.ball]
    change frame (put 0) = 0
    rw [map_zero,map_zero]
  have hx' : lie chart (0 : Vec R) (delta : Tensor R) = 0 := by funext i j; simp [lie]
  have hp : pair delta (u.P d) = constField (r+2*r) := by
    rw [Atlas.P,hz]
    change pair _ (Real.exp (-(2*(kick s p).1)) • _ + _) = _
    rw [corrected h.ball,screw_trace]
    simp [kick]
  have e := congrArg (eval x) (b.isFree h.ball).trace
  rw [Gauge.speed,residual,(h.lapse_shift b).2,hx,add_zero,hx',add_zero,pair_sub,pair_mul,
    pair_add,pair_rate,pair_rate,drift,bend,kick_weight h.ball,one_smul,TorusMetric.normal,
    kick_metric h.ball,delta_both,pair_rate,pair_sub,pair_rate,pair_mul,hp,delta_trace] at e
  simp only [map_sub,map_add,map_mul,map_smul,map_ofNat,eval_constField,map_zero,smul_eq_mul] at e
  change eval x (b.N (lift (kick s p))) *
    (-c/2*3+Real.exp (-s)*(2*(r+2*r)-(r+2*r)*3))-2*3 = 0 at e
  linarith only [e]

#print axioms lapse_eq

theorem lapse_square (h : Prepared u (kick s p)) (b : Gauge u) (x : Point) :
    (c^2+(16/3)*Real.exp (-(6*s))*p^2) * (eval x (b.N (lift (kick s p))))^2 = 16 := by
  obtain ⟨r,hz⟩ := h.isotropic
  have ht := trace_quadratic h.ball hz
  have hn := lapse_eq h hz b x
  have he : (c+2*Real.exp (-s)*r)^2 = c^2+(16/3)*Real.exp (-(6*s))*p^2 := by
    rw [show -(6*s) = (-s + -s) + (-(2*s) + -(2*s)) by ring,
      Real.exp_add,Real.exp_add,Real.exp_add]
    linear_combination (4/3)*Real.exp (-s) * ht
  rw [← he,← mul_pow,hn]
  norm_num

theorem lapse_smaller (h : Prepared u (kick s p)) (hp : p ≠ 0) (b : Gauge u) (x : Point) :
    (eval x (b.N (lift (kick s p))))^2 < 16/c^2 := by
  rw [lt_div_iff₀ (sq_pos_of_ne_zero u.branch)]
  have hb : eval x (b.N (lift (kick s p))) ≠ 0 := by
    intro hzero
    have he := lapse_square h b x
    norm_num [hzero] at he
  nlinarith only [lapse_square h b x, mul_pos (mul_pos (Real.exp_pos (-(6*s)))
    (sq_pos_of_ne_zero hp)) (sq_pos_of_ne_zero hb)]

#print axioms lapse_square
#print axioms lapse_smaller

end ADM.Quantum.TorusAtlas.Helix
