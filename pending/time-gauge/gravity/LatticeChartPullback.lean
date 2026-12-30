import LatticeChartSmooth

/-! # The true ADM one-form on the common chart -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open HJ.Flow (hubble)
open scoped ContDiff
variable {S : Finset Site} {s c : ℝ} (u : Chart S s c) {d : Input S} {t : ℝ}

theorem Inside.nhds (h : Inside s t d) : ∀ᶠ y in 𝓝 d, Inside s t y := by
  have e : Continuous (fun d : Input S => |Real.exp (-d.1)-Real.exp (-s)|) := by fun_prop
  have k (l : Input S →L[ℝ] Coord S) (hl : ∀ i b, |l d i b| < t) :
      ∀ᶠ y in 𝓝 d, ∀ i b, |l y i b| < t := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun b => ?_
    have hb : Continuous (fun d => |l d i b|) := by fun_prop
    exact hb.continuousAt.eventually (gt_mem_nhds (hl i b))
  filter_upwards [e.continuousAt.eventually (gt_mem_nhds h.scale),
    k (xAngle S) h.x,k (pAngle S) h.p] with y hy hx hp
  exact ⟨h.radius,hy,hx,hp⟩

def Chart.tangent (d v : Input S) :=
  Real.exp (2*d.1) • field v.2.1 + (2*v.1) • u.q d

/-- The tangent is computed from the actual configuration as the active
coordinates change jointly, including the log scale. -/
theorem Chart.has_tangent (hd : Inside s u.t d) (v : Input S) (i j : I) (x : Point) :
    HasDerivAt (fun r : ℝ => eval x (u.q (d+r • v) i j))
      (eval x (u.tangent d v i j)) 0 := by
  let A := delta + field d.2.1
  let B := field v.2.1
  have h : HasDerivAt (fun r : ℝ => Real.exp (2*(d.1+r*v.1)) *
      (eval x (A i j) + r*eval x (B i j))) (eval x (u.tangent d v i j)) 0 := by
    have a := ((((hasDerivAt_id' (0:ℝ)).mul_const v.1).const_add d.1).const_mul 2).exp
    have b := ((hasDerivAt_id' (0:ℝ)).mul_const (eval x (B i j))).const_add (eval x (A i j))
    convert a.mul b using 1
    rw [Chart.tangent,u.physical_metric hd]
    simp only [A,B,Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul,zero_mul,add_zero]
    ring
  have he : Tendsto (fun r : ℝ => d + r • v) (𝓝 0) (𝓝 d) := by
    simpa only [zero_smul,add_zero] using (show Continuous
      (fun r : ℝ => d + r • v) by fun_prop).tendsto 0
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [he.eventually hd.nhds] with r hr
  rw [u.physical_metric hr]
  simp only [A,B,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    field_add,field_scale,Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul,add_assoc]

def Chart.liouville (d v : Input S) := avg (pair (u.W d).P (u.tangent d v))

/-- Momentum canonically dual to log scale after subtracting the
volume gradient. -/
def Chart.scaleMomentum (d : Input S) := 2 * avg (pair (u.P d) (u.q d))

theorem Chart.pullback (d v : Input S) :
    u.liouville d v = c * dVol (u.z d) (u.tangent d v) +
      coordinates S (extend d.2.2) (extend v.2.1) + v.1 * u.scaleMomentum d := by
  have hU : avg (pair (u.P d) (field v.2.1)) =
      Real.exp (-(2*d.1)) * coordinates S (extend d.2.2) (extend v.2.1) := by
    rw [Chart.P,add_pair,rate_pair,map_add,map_smul,smul_eq_mul,field,field,
      (u.complement d).normal.metric,add_zero,coordinate_pair]
  have hP : (u.W d).P = c • (volumeCovector (u.z d) 1).1 + u.P d := rfl
  rw [Chart.liouville,hP,add_pair,rate_pair,map_add,map_smul,smul_eq_mul,dVol_eq,add_assoc]
  congr 1
  rw [Chart.tangent,pair_add,pair_rate,pair_rate,map_add,map_smul,map_smul,hU,
    smul_eq_mul,smul_eq_mul,Real.exp_neg,Chart.scaleMomentum]
  field_simp

theorem Chart.coefficient (hd : Inside s u.t d) :
    u.H d = -hubble c * u.scaleMomentum d := by
  have h : avg (pair (field d.2.2) delta) = 0 := by
    rw [pair_comm,(field_trig _).trace,map_zero]
  have e : avg (pair (u.Z d) delta) = avg (diag (u.Z d)) := by rw [pair_comm,pair_delta]
  have f : avg (pair (u.Z d) (field d.2.1)) = 0 := (u.complement d).normal.metric _ _
  have k : avg (pair (field d.2.2) (field d.2.1)) =
      coordinates S (extend d.2.2) (extend d.2.1) := coordinate_pair _ _ _
  simp only [Chart.H,ham,Chart.scaleMomentum,hubble,u.physical_metric hd,Chart.P,add_pair,
    rate_pair,pair_add,pair_rate,map_smul,map_add,f,k,h,e,smul_eq_mul,Real.exp_neg]
  field_simp
  ring

theorem Chart.canonical (hd : Inside s u.t d) (v : Input S) :
    u.liouville d v = c * dVol (u.z d) (u.tangent d v) +
      (∑ i : ↥S, (d.2.2 i 0 * v.2.1 i 0 + d.2.2 i 1 * v.2.1 i 1)) -
      (v.1/hubble c) * u.H d := by
  have k : hubble c ≠ 0 := by unfold hubble; exact div_ne_zero (neg_ne_zero.mpr u.branch) (by norm_num)
  rw [u.pullback,coordinate_sum,u.coefficient hd]
  field_simp
  ring

#print axioms Chart.has_tangent
#print axioms Chart.canonical
#print axioms Chart.coefficient
end ADM.Quantum.LatticeChart
