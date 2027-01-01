import TorusMovingCurvPoint

/-! # Two equal-displacement Taylor gaps

The full base gives the actual weighted Bregman remainder. The comparison
base keeps its metric value and replaces the reference gradient and the
weight jet by zero, one and zero. Its first variation vanishes, while its
endpoint retains exactly the competitor's inverse metric and density.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving.Curv
open TorusSpace Wheeler Filter
open scoped Topology ContDiff
open TorusAtlas (Atlas Ball Gauge frame)
open EinsteinVertex (gradient raised)
open Taylor (point)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open LatticeReduced (connectionLinear)
variable {s c : ℝ} {u : Atlas s c} {d z : Input}


theorem data_add (hd : Ball s u.t d) (hz : Ball s u.t z) (f : R) (x : Point) :
    data (u.core d) f x = data (u.core z) f x + step (X d z) x := by
  simp only [data,step,metric_add hd hz,Taylor.point_add,Prod.mk_add_mk,add_zero]
  have he (k : I) : dT chart k ((g (u.core z)).q + X d z) =
      dT chart k (g (u.core z)).q + dT chart k (X d z) := by
    funext i j
    exact map_add _ _ _
  simp only [he,Taylor.point_add]
  rfl

theorem step_smul (c : ℝ) (Y : Tensor R) (x : Point) :
    step (c • Y) x = c • step Y x := by
  simp only [step,Prod.smul_mk,smul_zero]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i j
    exact map_smul (eval x) c (Y i j)
  · funext k i j
    change eval x (chart.d k (c • Y i j)) = c • eval x (chart.d k (Y i j))
    rw [Derivation.map_smul,map_smul]

private theorem line (p h : Block) (hp : 0 < det p.1) :
    HasDerivAt (fun t : ℝ => F (p + t • h)) (fderiv ℝ F p h) 0 := by
  have ht : HasDerivAt (fun t : ℝ => p + t • h) h 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const h).const_add p
  exact ((F_smooth hp).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 ht (by simp)

theorem eval_slope (hz : Ball s u.t z) (e : Input) (f : R) (x : Point) :
    eval x (slope (u.core z) f (frame e.2.1)) =
      fderiv ℝ F (data (u.core z) f x) (step (frame e.2.1) x) := by
  have h₁ := (smeared_jet (Z:=fun t : ℝ => u.core (z+t • e)) (core_jet hz e) f).base.pointwise x
  simp only [zero_smul,add_zero,eval_smeared] at h₁
  apply h₁.unique
  apply (line _ _ (data_pos _ _ _)).congr_of_eventuallyEq
  have hp : Tendsto (fun t : ℝ => z + t • e) (𝓝 0) (𝓝 z) := by
    simpa using (show Continuous (fun t : ℝ => z + t • e) by fun_prop).tendsto 0
  filter_upwards [hp.eventually hz.nhds] with t ht
  rw [data_add ht hz,X,Prod.snd_add,Prod.fst_add,add_sub_cancel_left,
    Prod.smul_snd,Prod.smul_fst,map_smul,step_smul]

theorem eval_remainder (b : Gauge u) (hd : Ball s u.t d) (hz : Ball s u.t z) (x : Point) :
    eval x (remainder b d z) =
      Taylor.gap F (data (u.core z) (m b z) x) (step (X d z) x) := by
  rw [remainder,map_sub,map_sub,eval_smeared,eval_smeared,data_add hd hz,Taylor.gap]
  exact congrArg (_ - ·) (eval_slope hz (d-z) _ _)

private theorem pure (q : Tensor ℝ) (H : Connection ℝ) :
    F (q,H,1,0) = EinsteinVertex.contract (density q) (gamma q H) (gamma q H) := by
  simp [F,form,dot]

private theorem scaled (q U : Tensor ℝ) (H : Connection ℝ) (t : ℝ) :
    F ((q,0,1,0) + t • (U,H,0,0) : Block) =
      t * (t * F ((q,H,1,0) + t • (U,0,0,0) : Block)) := by
  simp only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,zero_add,add_zero,pure,gamma,
    EinsteinVertex.first_mul,EinsteinVertex.raised_mul₂,
    EinsteinVertex.contract_mul₂,EinsteinVertex.contract_mul₃]

private theorem base_zero (q U : Tensor ℝ) (H : Connection ℝ) (hq : 0 < det q) :
    F (q,0,1,0) = 0 ∧ fderiv ℝ F (q,0,1,0) (U,H,0,0) = 0 := by
  have h₀ := scaled q U H 0
  simp only [zero_smul,add_zero,zero_mul] at h₀
  refine ⟨h₀,?_⟩
  have h := (hasDerivAt_id' (0:ℝ)).mul
    ((hasDerivAt_id' (0:ℝ)).mul (line (q,H,1,0) (U,0,0,0) hq))
  simp only [Pi.mul_apply,zero_mul,mul_zero,add_zero] at h
  exact (line (q,0,1,0) (U,H,0,0) hq).unique
    (h.congr_of_eventuallyEq (Eventually.of_forall (scaled q U H)))

def leading (w : Q) (Y : Tensor R) : R :=
  let C := raised (g w).b (connectionLinear Y)
  EinsteinVertex.contract (g w).dens C C

theorem avg_leading (w : Q) (Y : Tensor R) :
    avg (leading w Y) = TorusStaticCurv.coeff w Y := rfl

theorem eval_leading (hd : Ball s u.t d) (hz : Ball s u.t z) (x : Point) :
    eval x (leading (u.core d) (X d z)) =
      Taylor.gap F (base (u.core z) x) (step (X d z) x) := by
  have hb := base_zero (point x (g (u.core z)).q) (point x (X d z))
    (fun k => point x (dT chart k (X d z))) (data_pos (u.core z) 1 x)
  have he := Taylor.point_add x (g (u.core z)).q (X d z)
  rw [← metric_add hd hz] at he
  simp only [Taylor.gap,base,step,hb.1,hb.2,Prod.mk_add_mk,zero_add,add_zero,
    sub_zero,← he,pure,density_point,gamma_point]
  simp only [leading,EinsteinVertex.contract_eq,point,map_sum,map_mul,map_sub]

#print axioms data_add
#print axioms step_smul
#print axioms eval_slope
#print axioms eval_remainder
#print axioms avg_leading
#print axioms eval_leading
end ADM.Quantum.Motion.Moving.Curv
