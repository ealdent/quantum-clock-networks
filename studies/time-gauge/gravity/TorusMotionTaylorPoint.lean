import TorusMotionTaylorBase

/-! # The ADM remainder as a finite matrix Taylor gap -/
noncomputable section
namespace ADM.Quantum.Motion.Taylor
open Filter Set TorusSpace Wheeler
open scoped Topology ContDiff
open TorusAtlas (Atlas)
open EinsteinKinetic (MatJet)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 960000

abbrev Block := Tensor ℝ × Tensor ℝ

def point (x : Point) (A : Tensor R) : Tensor ℝ := fun i j => eval x (A i j)

def kinetic (p : Block) : ℝ :=
  (Real.sqrt (det p.1))⁻¹ *
    (pair p.2 (both p.1 p.2) - (1/2:ℝ) * (pair p.1 p.2 * pair p.1 p.2))

def origin : Block := (delta,0)

def data {s c : ℝ} (u : Atlas s c) (d : Input) (x : Point) : Block :=
  (point x (g (u.core d)).q,point x (u.P d))

def stepWave (d : Input) (x : Point) : Block := (point x (waveQ d),0)

theorem kinetic_smooth {p : Block} (hp : 0 < det p.1) : ContDiffAt ℝ 3 kinetic p := by
  have hd : ContDiffAt ℝ 3 (fun z : Block => det z.1) p := by unfold det; fun_prop
  refine ((hd.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne').mul ?_
  unfold pair both
  fun_prop

theorem kinetic_center : ContDiffAt ℝ 3 kinetic origin :=
  kinetic_smooth (by simp [origin,det,delta])

theorem eval_det (x : Point) (A : Tensor R) : det (point x A) = eval x (det A) := by
  simp only [det,point,map_mul,map_add,map_sub]

theorem eval_kappa (z : Q) (P : Tensor R) (x : Point) :
    eval x (kappa z P P) = kinetic (point x (g z).q,point x P) := by
  rw [kappa,map_mul,Osgood.Static.inv_density,kinetic,eval_det]
  rfl

theorem slope_kinetic (z : Q) {P X : Tensor R} (hp : Sym P) (hx : Sym X) (x : Point) :
    fderiv ℝ kinetic (point x (g z).q,point x P) (point x X,0) =
      eval x (pair X (slopeK z P)) := by
  let v := region.move z (pack (X,0))
  have hv : v 0 = z := region.start z _
  have hq : MatJet (fun t => (g (v t)).q) X := by
    intro i j
    simpa only [read_q,velocity_q,project_pack (X,0) hx,unpack_pack] using
      region.jet z (metric.q i j) (pack (X,0))
  have h₁ := (slopeK_jet hp hq).base.pointwise x
  rw [hv] at h₁
  have h₂ : HasDerivAt (fun t => point x (g (v t)).q) (point x X) 0 := by
    exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => (hq i j).base.pointwise x
  have h₃ : HasDerivAt (fun t => (point x (g (v t)).q,point x P)) (point x X,0) 0 :=
    h₂.prodMk (hasDerivAt_const _ _)
  have hpnt : 0 < det (point x (g (v 0)).q) := by
    rw [eval_det]
    exact (admissible _).2.2.2 x
  have hk := ((kinetic_smooth (p:=(point x (g (v 0)).q,point x P)) hpnt).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt
      (f:=fun t => (point x (g (v t)).q,point x P)) 0 h₃
  simp only [eval_kappa] at h₁
  simpa only [hv] using hk.unique h₁

theorem point_add (x : Point) (A B : Tensor R) :
    point x (A+B) = point x A + point x B := by
  funext i j
  exact map_add _ _ _

theorem rest_gap {z z₀ : Q} {P X : Tensor R} (hp : Sym P) (hx : Sym X)
    (he : (g z).q = (g z₀).q + X) (x : Point) :
    eval x (restK z z₀ X P) =
      gap kinetic (point x (g z₀).q,point x P) (point x X,0) := by
  rw [restK,diffK,map_sub,map_sub,eval_kappa,eval_kappa,pair_comm (slopeK z₀ P) X,
    he,point_add,gap,slope_kinetic _ hp hx]
  simp only [Prod.mk_add_mk,add_zero]

#print axioms kinetic_smooth
#print axioms kinetic_center
#print axioms eval_det
#print axioms eval_kappa
#print axioms slope_kinetic
#print axioms point_add
#print axioms rest_gap
end ADM.Quantum.Motion.Taylor
