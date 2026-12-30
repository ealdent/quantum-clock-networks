import TorusMovingCurvBase

/-! # First variation before and after the Palatini integration by parts

The two densities have identical averages, including their derivatives.
All variations below keep the weight fixed. The pointwise Taylor estimate
will use only the density with first spatial derivatives.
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

open EinsteinKinetic (MatJet)
open TorusModuli.Hamilton.Force (local_jet fixedScalar)
variable {s c : ℝ} {u : Atlas s c} {d z : Input}

/-- Supply the density, connection and both entries of the weight jet. -/
def form {S : Type} [CommRing S] (D : Tensor S) (C : Connection S) (a : S) (da : Vec S) : S :=
  a * EinsteinVertex.contract D C C - dot da (top C D - applyVec D (trace C))

def smeared (w : Q) (f : R) : R :=
  form (g w).dens (g w).G f (grad chart f)

theorem avg_smeared (w : Q) (f : R) :
    avg (smeared w f) = avg (f * rho w) := by
  rw [smeared,form,map_sub,Curvature.smeared]
  rfl

def expression (f : R) : Quantum.L :=
  form metric.dens metric.G (region.constant f) (fun i => region.constant (chart.d i f))

theorem read_expression (w : Q) (f : R) :
    region.read w (expression f) = smeared w f := by
  simp only [expression,smeared,form,EinsteinVertex.contract_eq,dot,top,applyVec,trace,
    diag,slice,pair,grad,Pi.sub_apply,Metric.dens,Pi.smul_apply,smul_eq_mul,map_sub,
    map_mul,map_sum,Region.read_const,read_v,read_b,read_G]

def slope (w : Q) (f : R) (Y : Tensor R) : R :=
  region.velocity w (expression f) (pack (Y,0))

theorem smeared_jet {Z : ℝ → Q} {Y : Tensor R}
    (hq : MatJet (fun t => (g (Z t)).q) Y) (f : R) :
    JetVariation (fun t => smeared (Z t) f) (slope (Z 0) f Y) := by
  have h := local_jet hq (expression f)
  simp only [read_expression] at h
  exact h

theorem rho_jet {Z : ℝ → Q} {Y : Tensor R}
    (hq : MatJet (fun t => (g (Z t)).q) Y) :
    JetVariation (fun t => rho (Z t))
      (region.velocity (Z 0) (metric.v * metric.ric) (pack (Y,0))) := by
  have h := local_jet hq (metric.v * metric.ric)
  have hf (t : ℝ) : g (fixedScalar Z t) = g (Z t) := rfl
  simpa only [map_mul,read_v,EinsteinKinetic.read_ric,hf,rho] using h

theorem core_jet (hz : Ball s u.t z) (e : Input) :
    MatJet (fun t : ℝ => (g (u.core (z + t • e))).q) (frame e.2.1) := by
  have hp : Tendsto (fun t : ℝ => z + t • e) (𝓝 0) (𝓝 z) := by
    simpa using (show Continuous (fun t : ℝ => z + t • e) by fun_prop).tendsto 0
  intro i j
  refine (JetVariation.line ((g (u.core z)).q i j) ((frame e.2.1) i j)).congr ?_
  filter_upwards [hp.eventually hz.nhds] with t ht
  rw [metric_add ht hz,X,Prod.snd_add,Prod.fst_add,add_sub_cancel_left,
    Prod.smul_snd,Prod.smul_fst,map_smul]
  rfl

private theorem along (b : Gauge u) (hd : Ball s u.t d) (hz : Ball s u.t z) (e : Input) :
    HasDerivAt (fun t : ℝ => avg (m b z * rho (u.core (d + t • e))))
      (fderiv ℝ (fun y => A b y z) d e) 0 := by
  have hp : HasDerivAt (fun t : ℝ => d + t • e) e 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add d
  have h := ((A_smooth b hd hz).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hp (by simp)
  simpa only [Function.comp_def,A] using h

/-- Derivative in every direction of the Banach chart, also for varying scale
or momentum. The normalized curvature sees only the free position. -/
theorem A_fderiv (b : Gauge u) (hd : Ball s u.t d) (hz : Ball s u.t z) (e : Input) :
    fderiv ℝ (fun y => A b y z) d e =
      avg (slope (u.core d) (m b z) (frame e.2.1)) := by
  have h := along b hd hz e
  have h' := (smeared_jet (Z:=fun t : ℝ => u.core (d+t • e)) (core_jet hd e) (m b z)).base.average
  simp only [zero_smul,add_zero,avg_smeared] at h'
  exact h.unique h'

theorem A_fderiv_rho (b : Gauge u) (hd : Ball s u.t d) (hz : Ball s u.t z) (e : Input) :
    fderiv ℝ (fun y => A b y z) d e = avg (m b z *
      region.velocity (u.core d) (metric.v * metric.ric) (pack (frame e.2.1,0))) := by
  have h := along b hd hz e
  have h' := ((JetVariation.const (m b z)).mul
    (rho_jet (Z:=fun t : ℝ => u.core (d+t • e)) (core_jet hd e))).base.average
  simp only [zero_smul,add_zero,zero_mul,zero_add] at h'
  exact h.unique h'

def remainder (b : Gauge u) (d z : Input) : R :=
  smeared (u.core d) (m b z) - smeared (u.core z) (m b z) -
    slope (u.core z) (m b z) (X d z)

theorem gap_eq (b : Gauge u) (hz : Ball s u.t z) (d : Input) :
    gap b d z = avg (remainder b d z) := by
  rw [gap,A_fderiv b hz hz,remainder,map_sub,map_sub,avg_smeared,avg_smeared]
  rfl

#print axioms avg_smeared
#print axioms read_expression
#print axioms smeared_jet
#print axioms rho_jet
#print axioms core_jet
#print axioms A_fderiv
#print axioms A_fderiv_rho
#print axioms gap_eq
end ADM.Quantum.Motion.Moving.Curv
