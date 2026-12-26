import ClockFlow.ClockRecovery

/-! One sequence of optimal distant readings fixes all earlier
probabilities on the input, including cuts at untested distances. -/
noncomputable section
namespace ClockFlow.Persistent.Source
open Module Backward Sustained Filter Topology Prediction
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {q a : ℝ} {H : Band Y q} {C : Source H} {x : Y} {f : ℕ → ℕ}

def law (a q : ℝ) (k : ℕ) := a*Distance.wave k (pole q)+(1-a)*q^k

omit [CompleteSpace Y] in
theorem norm_sq (e : C.g x = a • H.P x) (s : ‖H.P x‖ = 1) :
    ‖C.e x‖^2 = a*(1-a) := by
  rw [← real_inner_self_eq_norm_sq,C.covariance,v,e,real_inner_smul_left,inner_sub_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,s]
  ring

omit [CompleteSpace Y] in
theorem optimum (p : 0 < a) (e : C.g x = a • H.P x) (s : ‖H.P x‖ = 1)
    (u : Tendsto f atTop atTop) (b : Tendsto (fun j => ‖C.B (f j) (H.P x)‖^2 / (q^(f j))^2)
      atTop (𝓝 (2*(1-a)/a))) : C.optimal x f := by
  refine ⟨u,?_⟩
  rw [norm_sq e s,show 2*(a*(1-a)) = a^2*(2*(1-a)/a) by field_simp]
  apply (b.const_mul (a^2)).congr'
  filter_upwards with j
  rw [Function.comp_apply,probability,e,map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_div_assoc]

theorem vector (e : C.g x = a • H.P x) (h : C.optimal x f)
    (full : C.complete) {k : ℕ} {U : End ℝ Y} (d : C.Cut k U) :
    law a q k • U (H.P x) = op H.T.toLinearMap k (C.A (H.P x)) := by
  have g := rigidity h full d
  rw [v,e,show Distance.wave k (pole q) • (a • H.P x)+q^k • (H.P x-a • H.P x)
      = law a q k • H.P x by unfold law; module,map_smul] at g
  exact g

theorem scalar_tail (p : 0 < a) (r : a < 1) (e : C.g x = a • H.P x)
    (s : ‖H.P x‖ = 1) (u : Tendsto f atTop atTop)
    (b : Tendsto (fun j => ‖C.B (f j) (H.P x)‖^2 / (q^(f j))^2)
      atTop (𝓝 (2*(1-a)/a))) (full : C.complete)
    {k : ℕ} {U : End ℝ Y} (d : C.Cut k U) :
    ‖H.P x-U (H.P x)‖^2 = tail a q k := by
  have w := vector e (optimum p e s u b) full d
  have t := congrArg (inner ℝ (H.P x)) w
  have m : H.T.toLinearMap (H.P x) = pole q • H.P x := H.zero _
  have l : inner ℝ (H.P x) (C.A (H.P x)) = a := by
    rw [← C.sum,inner_add_right,e,C.orth,real_inner_smul_right,real_inner_self_eq_norm_sq,s]
    ring
  change inner ℝ (H.P x) _ = inner ℝ (H.P x) _ at t
  rw [real_inner_smul_right,d.proj,← symmetric _ H.self,eigen _ m,real_inner_smul_left,l,
    law,pole,Distance.exterior H.pos] at t
  have g := d.proj.split (H.P x)
  rw [s] at g
  have z := pow_pos H.pos k
  have : 0 < 2-a := by linarith
  rw [tail,eq_div_iff (by positivity)]
  field_simp at t
  nlinarith only [t,congrArg (fun w : ℝ => (a+(2-a)*(q^k)^2)*w) g]

end ClockFlow.Persistent.Source
