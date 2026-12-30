import TorusHomogeneousRead

/-! # Homogeneity of the reconstructed ADM data, lapse and shift -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open TensorForm (Index)
open LatticeLift LatticeReduced
open LatticeAtlas (Free Sequence coefficient site)
open TorusModuli (Hom Input)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

open TorusMetric
open LatticeChart (shifted shifted_scale shifted_delta shifted_add)
open TorusLapse (shift_sum)
variable {v : Point}

private theorem volume_fixed (z : Q) (hq : shifted v (g z).q = (g z).q) :
    translate v (g z).v = (g z).v := by
  apply eval_ext
  intro x
  change Real.sqrt (eval (x+v) (det (g z).q)) = Real.sqrt (eval x (det (g z).q))
  conv_rhs => rw [← hq]
  rfl

private theorem inverse_fixed (z : Q) (hq : shifted v (g z).q = (g z).q) :
    shifted v (g z).b = (g z).b := by
  have h : act (shifted v (g z).b) (shifted v (g z).q) = shifted v (act (g z).b (g z).q) := by
    funext i j
    simp only [act,shifted,shift_sum,translate_mul]
  rw [hq,(g z).inverse,shifted_delta] at h
  calc
    shifted v (g z).b = act (act (shifted v (g z).b) (g z).q) (g z).b := by
      rw [act_assoc,(g z).reverse,act_delta]
    _ = (g z).b := by rw [h,delta_act]

theorem Pure.physical_shift (hp : Pure d) (hd : Ball s u.t d) (v : Point) :
    shifted v (u.W d).P = (u.W d).P := by
  have hq := hp.metric_shift hd v
  have he : shifted v (volumeCovector (u.z d) 1).1 = (volumeCovector (u.z d) 1).1 := by
    change (translate v (1 * half R * (g (u.z d)).v)) • shifted v (g (u.z d)).b = _
    rw [translate_mul,translate_mul,inverse_fixed (u.z d) hq,volume_fixed (u.z d) hq]
    rfl
  change shifted v (c • (volumeCovector (u.z d) 1).1 + u.P d) = _
  rw [shifted_add,shifted_scale,he,hp.momentum_shift hd v]
  rfl

private theorem drift_fixed (r : ℝ) (z : Q) {P : Tensor R}
    (hq : shifted v (g z).q = (g z).q) (hp : shifted v P = P) :
    shifted v (drift r z P) = drift r z P := by
  have hw : translate v (g z).w = (g z).w := by
    apply eval_ext
    intro x
    change (eval x (translate v (g z).v))⁻¹ = (eval x (g z).v)⁻¹
    rw [volume_fixed z hq]
  have he : shifted v (TorusMetric.normal (g z).q P) = TorusMetric.normal (shifted v (g z).q) (shifted v P) := by
    funext i j
    simp only [TorusMetric.normal,ADM.both,pair,shifted,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
      translate_sub,translate_smul,translate_mul,shift_sum]
  rw [drift,shifted_scale]
  change Real.exp (-r) • (translate v (g z).w • shifted v (TorusMetric.normal (g z).q P)) = _
  rw [hw,he,hq,hp]
  rfl

theorem Pure.gauge_shift (hp : Pure d) (hd : Ball s u.t d) (b : Gauge u) (v : Point) :
    translate v (b.N d) = b.N d ∧ TorusLapse.move v (b.shift d) = b.shift d := by
  have hg : TorusLapse.Gauge c (u.X d) (drift d.1 (u.core d) (u.P d))
      (b.N d) (b.shift d) := ⟨b.isFree hd,b.zero d⟩
  have hX : shifted v (u.X d) = u.X d := by rw [u.X_eq hd,Pure.frame_shift hp.1]
  have hq : shifted v (g (u.core d)).q = (g (u.core d)).q := by
    rw [u.metric,shifted_add,shifted_delta,hX]
  have hm := hg.translate v
  rw [hX,drift_fixed _ _ hq (hp.momentum_shift hd v)] at hm
  exact (b.mean_zero_unique hd _ _ hm.mean).mp hm.free

private theorem homogeneous_function {f : R} (h : ∀ v, translate v f = f) :
    f = eval 0 f • (1:R) := by
  apply eval_ext
  intro x
  have he := congrArg (eval 0) (h x)
  simpa only [eval_translate,zero_add,map_smul,map_one,smul_eq_mul,mul_one] using he

/-- On homogeneous data the normalized shift vanishes and the lapse is
spatially constant. Its time dependence is the one determined by the atlas. -/
theorem Pure.gauge (hp : Pure d) (hd : Ball s u.t d) (b : Gauge u) :
    b.N d = eval 0 (b.N d) • (1:R) ∧ b.shift d = 0 := by
  refine ⟨homogeneous_function (fun v => (hp.gauge_shift hd b v).1),?_⟩
  funext i
  have hi := homogeneous_function (f := b.shift d i)
    (fun v => congrFun (hp.gauge_shift hd b v).2 i)
  have hz := b.zero d i
  rw [hi,map_smul,avg_one,smul_eq_mul,mul_one] at hz
  rw [hi,hz,zero_smul]
  rfl

#print axioms Pure.physical_shift
#print axioms Pure.gauge

end ADM.Quantum.TorusAtlas.Homogeneous
