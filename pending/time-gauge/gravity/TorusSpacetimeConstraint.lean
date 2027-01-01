import TorusSpacetimeForce

/-! # Scalar and Codazzi projections from the actual ADM constraints -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000


namespace Leaf
variable (f : Leaf)

theorem square_L : diag (act f.L f.L) = pair f.w.P (ADM.both f.m.q f.w.P) := by
  rw [L,act_assoc,both_act,sym_transpose f.m.sq]
  have hb : Sym (act f.m.q (act f.w.P f.m.q)) := by
    simpa only [both_act,sym_transpose f.m.sq] using both_sym f.m.q f.w.sym
  exact diag_pair _ hb

/-- The Hamiltonian constraint in extrinsic curvature variables. -/
theorem Vacuum.hamiltonian {f : Leaf} {Λ : ℝ} (h : f.Vacuum Λ) :
    diag (act f.A f.A) = f.S^2 + f.m.ric - 2*constR R Λ := by
  rw [S_eq,A,scale_act,act_scale,sub_act,act_sub,act_sub,act_scale,
    scale_act,scale_act,act_scale,act_delta,delta_act,delta_act,
    diag_scale,diag_scale,diag_minus,diag_minus,diag_minus,diag_scale,diag_scale,
    diag_scale,diag_unit,f.square_L]
  have he := h.energy
  rw [Metric.kinetic,← f.diag_L,show constR R (minimal Λ).lam = half R from rfl] at he
  apply eval_ext
  intro x
  have he' := congrArg (eval x) he
  have hv := congrArg (eval x) f.m.volume
  simp only [map_mul,map_add,map_sub,map_neg,map_ofNat,map_pow,map_one,
    show eval x (half R) = 1/2 from rfl] at he' hv ⊢
  linear_combination (eval x f.m.w)*he' -
    (2*eval x (constR R Λ) - eval x f.m.ric)*hv

def covMixed (T : Tensor R) (k : I) :=
  dT chart k T + act (slice f.m.G k) T - act T (slice f.m.G k)

theorem cov_lower (T : Tensor R) (k : I) :
    f.covMixed (act T f.m.q) k = act (f.m.cov T k) f.m.q := by
  rw [covMixed,dT_act,Metric.cov,f.m.dq,act_add,add_act,add_act]
  simp only [act_assoc]
  abel

theorem A_lower :
    f.A = act (f.m.w • f.w.P) f.m.q + f.S • delta := by
  rw [A,S_eq,scale_act,L]
  ext i j
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem cov_A (k : I) : f.covMixed f.A k =
    act (f.m.cov (f.m.w • f.w.P) k) f.m.q + chart.d k f.S • delta := by
  have e := f.cov_lower (f.m.w • f.w.P) k
  conv_lhs => rw [A_lower]
  rw [covMixed,dT_add,dT_scale,dT_delta,smul_zero,zero_add,act_add,act_scale,
    add_act,scale_act delta _ f.S,delta_act,act_delta,← e,covMixed]
  abel

theorem Vacuum.cov_zero {f : Leaf} {Λ : ℝ} (h : f.Vacuum Λ) :
    f.m.divCov (f.m.w • f.w.P) = 0 := by
  have he := f.m.div_weight (f.m.w • f.w.P)
  rw [smul_smul,f.m.volume,one_smul,h.vector] at he
  have hv : f.m.w * f.m.v = 1 := (mul_comm _ _).trans f.m.volume
  have e := congrArg (f.m.w • ·) he
  simpa only [smul_zero,smul_smul,hv,one_smul] using e.symm

theorem Vacuum.codazzi {f : Leaf} {Λ : ℝ} (h : f.Vacuum Λ) (j : I) :
    (∑ i, (chart.d i (f.A i j) + trace f.m.G i * f.A i j -
      ∑ k, f.A i k * f.m.G k i j)) = chart.d j f.S := by
  have he : (∑ i, f.covMixed f.A i i j) = chart.d j f.S := by
    simp only [f.cov_A,Pi.add_apply,Pi.smul_apply,sum_add_distrib,smul_eq_mul]
    have e : (∑ i, act (f.m.cov (f.m.w • f.w.P) i) f.m.q i j) = 0 := by
      unfold act
      rw [sum_comm]
      simp_rw [← sum_mul]
      change dot (f.m.divCov (f.m.w • f.w.P)) (fun k => f.m.q k j) = _
      simp [h.cov_zero,dot]
    rw [e,zero_add]
    simp [delta]
  simp only [covMixed,Pi.sub_apply,Pi.add_apply,sum_sub_distrib,sum_add_distrib,
    trace_act f.m.G f.A f.m.torsion] at he
  rw [sum_sub_distrib,sum_add_distrib]
  exact he

end Leaf

#print axioms Leaf.Vacuum.hamiltonian
#print axioms Leaf.Vacuum.codazzi

end ADM.Quantum.TorusAtlas.Spacetime
