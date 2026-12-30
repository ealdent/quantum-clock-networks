import TorusMotionIdentityBase

/-! # Homogeneous data and the means of the two transverse perturbations -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open Real (exp)
variable {s c t : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {X A B P : Tensor R}
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 440000

open TorusModuli (matrix basis)
open TorusAtlas.Project (moment constant_moment)
open LatticeChart (Complement shifted)
open LatticeLift (pair_rate rate_pair)

theorem low_q_shift (hd : Ball s u.t d) (v : Point) :
    shifted v (g (u.core (low d))).q = (g (u.core (low d))).q := by
  rw [low_metric hd,LatticeChart.shifted_add,LatticeChart.shifted_delta,
    TorusAtlas.Homogeneous.uniform_shift]

theorem low_q_const (hd : Ball s u.t d) (i j k : I) :
    chart.d k ((g (u.core (low d))).q i j) = 0 := by
  rw [LatticeChart.constant_entry (fun v => (low_q_shift hd v).symm) i j,
    Derivation.map_smul,Derivation.map_one_eq_zero,smul_zero]

theorem low_p_const (hd : Ball s u.t d) (i j k : I) :
    chart.d k (u.P (low d) i j) = 0 := by
  rw [LatticeChart.constant_entry
    (fun v => ((low_pure d).momentum_shift (low_ball hd) v).symm) i j,
    Derivation.map_smul,Derivation.map_one_eq_zero,smul_zero]

theorem low_b_const (hd : Ball s u.t d) (i j k : I) :
    chart.d k ((g (u.core (low d))).b i j) = 0 :=
  TorusStaticKin.inverse_constant _ (low_q_const hd) i j k

theorem low_w_value (hd : Ball s u.t d) :
    (g (u.core (low d))).w = eval 0 (g (u.core (low d))).w • (1:R) := by
  let z := u.core (low d)
  apply eval_ext
  intro y
  have h : eval (0+y) (g z).v = eval 0 (g z).v := by
    change Real.sqrt (eval (0+y) (det (g z).q)) = Real.sqrt (eval 0 (det (g z).q))
    conv_rhs => rw [← low_q_shift hd y]
    rfl
  rw [zero_add] at h
  rw [map_smul,map_one,smul_eq_mul,mul_one,Osgood.Static.inv_density,
    Osgood.Static.inv_density,h]

theorem low_w_const (hd : Ball s u.t d) (k : I) :
    chart.d k (g (u.core (low d))).w = 0 := by
  conv_lhs => rw [low_w_value hd,Derivation.map_smul,Derivation.map_one_eq_zero,smul_zero]

theorem low_ric (hd : Ball s u.t d) : (g (u.core (low d))).ric = 0 := by
  rw [Metric.ric,TorusAtlas.Homogeneous.Einstein.spatial_flat
    (z := u.core (low d)) (low_q_shift hd),pair_zero]

theorem low_action (hd : Ball s u.t d) : EinsteinVertex.action (u.core (low d)) = 0 := by
  rw [EinsteinVertex.action,low_ric hd,mul_zero,map_zero]

theorem low_trace (_hd : Ball s u.t d) : pair (g (u.core (low d))).q delta = 3 := by
  rw [pair_comm,u.metric,pair_add,LatticeChart.delta_trace,(u.freeX _).trace,add_zero]

theorem waveP_complement (hd : Ball s u.t d) :
    Complement (waveP u d - exp (-(2*d.1)) • freeP d) := by
  have e : waveP u d - exp (-(2*d.1)) • freeP d = u.Z d - u.Z (low d) := by
    have f : d.2.2 = (low d).2.2 + high d.2.2 := by
      simp [low,high]
    rw [waveP,u.decoded_momentum hd,u.decoded_momentum (low_ball hd),freeP]
    conv_lhs => lhs; lhs; lhs; rhs; rw [f,map_add]
    rw [smul_add,show (low d).1 = d.1 from rfl]
    abel
  rw [e]
  refine ⟨fun i j => congrArg₂ (· - ·) ((u.complement d).sym i j)
    ((u.complement (low d)).sym i j),?_⟩
  intro F hF ht hv
  rw [pair_sub,map_sub,(u.complement d).cut F hF ht hv,
    (u.complement (low d)).cut F hF ht hv,sub_zero]

private theorem mean_zero (hs : Sym A) (ht : avg (pair delta A) = 0)
    (hp : ∀ j, avg (pair (basis j) A) = 0) (i j : I) : avg (A i j) = 0 := by
  have h₁ : Sym (moment A 1) := by
    intro i j
    simp only [moment,hs i j]
  have h₂ : diag (moment A 1) = 0 := by
    rw [pair_delta,diag,map_sum] at ht
    simpa only [diag,moment,mul_one] using ht
  obtain ⟨x,hx,_⟩ := TorusModuli.matrix_complete h₁ h₂
  have hn : x = 0 := by
    funext l
    have h := hp l
    rw [basis,← constant_moment,← hx,TorusModuli.matrix_pair] at h
    simpa [Pi.single_apply] using h
  have h0 : matrix (0:TorusModuli.Hom) i j = 0 := by
    have h := congrFun (congrFun TorusModuli.uniform_zero i) j
    replace h := congrArg (eval 0) h
    simpa only [TorusModuli.uniform,map_smul,map_one,smul_eq_mul,mul_one,Pi.zero_apply,
      map_zero] using h
  rw [hn] at hx
  rw [hx] at h0
  simpa only [moment,mul_one] using h0

theorem high_avg (x : Coord) (i j : I) : avg (frame (high x) i j) = 0 :=
  mean_zero (TorusAtlas.frame_free _).sym
    (by rw [(TorusAtlas.frame_free _).trace,map_zero])
    (fun l => TorusAtlas.frame_hom _ l) i j

theorem waveQ_avg (d : TorusAtlas.State) (i j : I) : avg (waveQ d i j) = 0 :=
  high_avg d.2.1 i j

theorem freeP_avg (d : TorusAtlas.State) (i j : I) : avg (freeP d i j) = 0 :=
  high_avg d.2.2 i j

theorem waveP_avg_zero (hd : Ball s u.t d) (i j : I) :
    avg ((waveP u d - meanP u d • (delta : Tensor R)) i j) = 0 := by
  refine mean_zero (A := waveP u d - meanP u d • (delta : Tensor R)) ?_ ?_ ?_ i j
  · intro k l
    simp only [Pi.sub_apply,Pi.smul_apply,waveP_sym u d k l,delta_sym k l]
  · have m : avg (3:R) = 3 := by
      rw [show (3:R) = (3:ℝ) • (1:R) by rw [Algebra.smul_def,map_ofNat,mul_one],
        map_smul,avg_one,smul_eq_mul,mul_one]
    rw [pair_sub,pair_rate,LatticeChart.delta_trace,map_sub,map_smul,m,smul_eq_mul,meanP]
    ring
  · intro l
    have h : pair (basis l) delta = 0 := by
      rw [pair_comm]
      exact (TorusModuli.uniform_probe _).trace
    rw [pair_sub,pair_rate,h,smul_zero,sub_zero,waveP,pair_sub,map_sub,u.readHom hd,
      u.readHom (low_ball hd)]
    change exp (-(2*d.1)) * d.2.2.1 l - exp (-(2*d.1)) * d.2.2.1 l = 0
    exact sub_self _

theorem waveP_mean (hd : Ball s u.t d) (i j : I) :
    avg (waveP u d i j) = meanP u d * (delta : Tensor ℝ) i j := by
  have h := waveP_avg_zero hd i j
  rw [Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,map_sub,map_smul,
    smul_eq_mul,sub_eq_zero] at h
  rw [h]
  by_cases e : i = j <;> simp [delta,e,avg_one]

#print axioms low_q_shift
#print axioms low_q_const
#print axioms low_p_const
#print axioms low_b_const
#print axioms low_w_value
#print axioms low_w_const
#print axioms low_ric
#print axioms low_action
#print axioms low_trace
#print axioms waveP_complement
#print axioms high_avg
#print axioms waveQ_avg
#print axioms freeP_avg
#print axioms waveP_avg_zero
#print axioms waveP_mean
end ADM.Quantum.Motion
