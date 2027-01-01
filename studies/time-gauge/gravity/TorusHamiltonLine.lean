import TorusHamiltonVariation

/-! # Vertical lines and the shifted Liouville form -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Hamilton
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced
open EinsteinKinetic (MatJet)
open LatticeShear (generator)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {S : Finset Site} {s c : ℝ} (u : Chart S s c) {d : Input S}

open HJ.Flow (hubble)
def line (d : Input S) (x p : Coord S) (t : ℝ) : Input S := d + t • ((0,x,p) : Input S)

@[simp] theorem line_zero (x p : Coord S) : line d x p 0 = d := by simp [line]
@[simp] theorem line_scale (x p : Coord S) (t : ℝ) : (line d x p t).1 = d.1 := by simp [line]

theorem line_deriv (x p : Coord S) : HasDerivAt (line d x p) (0,x,p) 0 := by
  simpa only [one_smul] using
    ((hasDerivAt_id' (0:ℝ)).smul_const ((0,x,p) : Input S)).const_add d

theorem line_inside (hd : Inside s u.t d) (x p : Coord S) :
    ∀ᶠ t in 𝓝 (0:ℝ), Inside s u.t (line d x p t) :=
  (line_deriv (d:=d) x p).continuousAt.eventually (by simpa using hd.nhds)

theorem metric_line (hd : Inside s u.t d) (x p : Coord S) :
    ∀ᶠ t in 𝓝 (0:ℝ), u.q (line d x p t) =
      u.q d + t • (Real.exp (2*d.1) • field x) := by
  filter_upwards [line_inside u hd x p] with t ht
  rw [u.physical_metric ht,line_scale,u.physical_metric hd]
  simp only [line,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,
    field_add,field_scale,← add_assoc,smul_add,smul_comm t (Real.exp _)]

theorem canonical (hd : Inside s u.t d) (w : Input S) :
    avg (pair (u.P d) (u.tangent d w)) =
      coordPair d.2.2 w.2.1 - (w.1/hubble c) * u.H d := by
  have k : hubble c ≠ 0 := div_ne_zero (neg_ne_zero.mpr u.branch) (by norm_num)
  rw [Chart.tangent,pair_add,pair_rate,pair_rate,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,u.test_P,u.coefficient hd,Chart.scaleMomentum]
  field_simp
  ring

theorem pair_line (w x p : Coord S) (t : ℝ) :
    coordPair (line d x p t).2.2 w = coordPair d.2.2 w + t * coordPair p w := by
  change coordPair (d.2.2 + t • p) w = _
  rw [← field_pair,field_add,field_scale,add_pair,rate_pair,map_add,map_smul,field_pair,field_pair]
  rfl

theorem fixed_metric (hd : Inside s u.t d) (w : Input S) (x p : Coord S) :
    ∀ᶠ t in 𝓝 (0:ℝ), avg (pair (u.P (line d x p t)) (u.tangent d w)) =
      (coordPair d.2.2 w.2.1 + t * coordPair p w.2.1) -
      (w.1/hubble c) * u.H (line d x p t) -
      (2*w.1)*t * (coordPair d.2.2 x + t * coordPair p x) := by
  filter_upwards [line_inside u hd x p,metric_line u hd x p] with t ht hq
  have h := canonical u ht w
  rw [Chart.tangent,line_scale,hq,smul_add,← add_assoc,← Chart.tangent,
    pair_add,pair_rate,pair_rate,pair_rate,map_add,map_smul,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,← line_scale (d:=d) x p t,u.test_P,pair_line,pair_line] at h
  linarith

#print axioms metric_line
#print axioms canonical
#print axioms fixed_metric

end ADM.Quantum.TorusModuli.Hamilton
