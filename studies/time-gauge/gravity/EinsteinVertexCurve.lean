import EinsteinVertexBase
import DustGeometry

/-! Actual positive metrics near the flat metric. The relevant Taylor
jet of exp(t h) is δ + t h + t² h²/2. All subsequent terms are free. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

open Wheeler

def secondMetric (h : Tensor R) := (1/2 : ℝ) • act h h

/-- The metric is δ+t η(t). JetVariation also controls spatial derivatives,
which matters when differentiating the curvature under the integral. -/
structure ExpJet (h : Tensor R) (η : ℝ → Tensor R) : Prop where
  symm : Sym h
  traceFree : pair delta h = 0
  start : η 0 = h
  symmetric : ∀ᶠ t in 𝓝 (0:ℝ), Sym (η t)
  velocity : ∀ i j, JetVariation (fun t => η t i j) (secondMetric h i j)

def polynomial (h : Tensor R) (t : ℝ) := h + t • secondMetric h

theorem polynomial_jet {h : Tensor R} (hs : Sym h) (ht : pair delta h = 0) :
    ExpJet h (polynomial h) := by
  refine ⟨hs,ht,by simp [polynomial],?_,fun _ _ => JetVariation.line _ _⟩
  have e := transpose_act h h
  rw [sym_transpose hs] at e
  refine Eventually.of_forall fun t i j => ?_
  have eq : act h h i j = act h h j i := congrFun (congrFun e j) i
  simp only [polynomial,secondMetric,Pi.add_apply,Pi.smul_apply,hs i j,eq]

def metricPath (η : ℝ → Tensor R) (t : ℝ) : Tensor R := delta + t • η t

@[simp] theorem metricPath_zero (η : ℝ → Tensor R) : metricPath η 0 = delta := by
  simp [metricPath]

def curve (η : ℝ → Tensor R) (t : ℝ) : Q := by
  classical
  exact if h : Admissible (metricPath η t) then config (metricPath η t) 0 h else flat 0

theorem curve_eq {η : ℝ → Tensor R} {t : ℝ} (h : Admissible (metricPath η t)) :
    (curve η t).val = pack (metricPath η t,0) := by
  rw [curve,dif_pos h]
  rfl

@[simp] theorem curve_zero (η : ℝ → Tensor R) : curve η 0 = flat 0 := by
  have h : Admissible (metricPath η 0) := by
    rw [metricPath_zero]
    exact (flat 0).property
  apply Subtype.ext
  rw [curve_eq h,metricPath_zero]
  rfl

namespace ExpJet
variable {h : Tensor R} {η : ℝ → Tensor R} (j : ExpJet h η)
include j

theorem metric_jet (a b : I) :
    JetVariation (fun t => metricPath η t a b) (h a b) := by
  have s : JetVariation (fun t : ℝ => t • (1:R)) 1 := by
    simpa only [zero_add] using JetVariation.line 0 1
  simpa only [metricPath,Pi.add_apply,Pi.smul_apply,smul_mul_assoc,one_mul,zero_smul,
    zero_mul,add_zero,zero_add,j.start] using
    (JetVariation.const (delta a b)).add (s.mul (j.velocity a b))

theorem admissible_near : ∀ᶠ t in 𝓝 (0:ℝ), Admissible (metricPath η t) := by
  have init : Admissible (metricPath η 0) := by
    rw [metricPath_zero]
    exact (flat 0).property
  have a := (j.metric_jet 0 0).base.positive init.2.1
  have b := (((j.metric_jet 0 0).mul (j.metric_jet 1 1)).sub
    ((j.metric_jet 0 1).mul (j.metric_jet 1 0))).base.positive init.2.2.1
  have c := (det_jet (q := metricPath η) j.metric_jet).base.positive init.2.2.2
  filter_upwards [a,b,c,j.symmetric] with t ha hb hc hs
  refine ⟨?_,ha,hb,hc⟩
  intro i k
  simp only [metricPath,Pi.add_apply,Pi.smul_apply,delta_sym i k,hs i k]

theorem configuration (k : J) :
    JetVariation (fun t => (curve η t).val k) (pack (h,0) k) := by
  have p : JetVariation (fun t => pack (metricPath η t,0) k) (pack (h,0) k) := by
    rcases k with _|⟨a,b⟩
    · exact JetVariation.const _
    · exact j.metric_jet a b
  apply p.congr
  filter_upwards [j.admissible_near] with t ht
  rw [curve_eq ht]

/-- All local ADM fields follow their genuine differential, even though
this path in configuration space need not be affine. -/
theorem local_jet (a : L) :
    JetVariation (fun t => region.read (curve η t) a)
      (region.velocity (flat 0) a (pack (h,0))) := by
  have e := Density.variation (F := fun t => (curve η t).val) j.configuration
    (fun t => region.valid_expr a (curve η t))
  simp only [curve_zero,region.expr_eval] at e
  rwa [Region.velocity,LinearMap.comp_apply,project_pack (h,0) j.symm,Density.tangent_eq]

theorem inverse (a b : I) :
    JetVariation (fun t => (g (curve η t)).b a b) (-h a b) := by
  simpa only [read_b,Dust.velocity_b,HJ.origin_inverse,project_pack (h,0) j.symm,
    unpack_pack,delta_both] using j.local_jet (metric.b a b)

theorem volume :
    JetVariation (fun t => (g (curve η t)).v) 0 := by
  simpa only [read_v,velocity_v,HJ.origin_inverse,project_pack (h,0) j.symm,
    unpack_pack,delta_both,Metric.dv,flat_q,j.traceFree,mul_zero] using j.local_jet metric.v

theorem density (a b : I) :
    JetVariation (fun t => (g (curve η t)).dens a b) (-h a b) := by
  simpa only [Metric.dens,Pi.smul_apply,smul_eq_mul,zero_mul,zero_add,curve_zero,
    HJ.origin_volume,one_mul] using j.volume.mul (j.inverse a b)
end ExpJet

#print axioms polynomial_jet
#print axioms ExpJet.admissible_near
#print axioms ExpJet.local_jet
#print axioms ExpJet.inverse
#print axioms ExpJet.density
end ADM.Quantum.EinsteinVertex
