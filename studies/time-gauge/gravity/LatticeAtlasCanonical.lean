import LatticeAtlasSynthesis
import LatticeAtlasHamiltonian

/-! # Pullback of the genuine spatial ADM one-form on the weighted chart -/
noncomputable section
namespace ADM.Quantum.LatticeAtlas
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open LatticeChart
open scoped ContDiff
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open TensorForm (Index K vector amplitude)
open LatticeTT (pol)
variable {s c t : ℝ} {d : State}

open HJ.Flow (hubble)

def modePair (p x : Sequence) := ∑' i, coefficient p i * coefficient x i

theorem mode_sum (p x : Sequence) :
    HasSum (fun i => coefficient p i * coefficient x i) (avg (pair (synthesize p) (synthesize x))) := by
  rw [pair_comm]
  exact (synthesis p).inner (synthesis x)

variable (u : Atlas s c)

def Atlas.tangent (d v : State) :=
  Real.exp (2*d.1) • synthesize v.2.1 + (2*v.1) • u.q d

/-- The tangent is computed from the actual configuration as the active
coordinates change jointly, including the log scale. -/
theorem Atlas.has_tangent (hd : Ball s u.t d) (v : State) (i j : I) (x : Point) :
    HasDerivAt (fun r : ℝ => eval x (u.q (d+r • v) i j))
      (eval x (u.tangent d v i j)) 0 := by
  let A := delta + synthesize d.2.1
  let B := synthesize v.2.1
  have h : HasDerivAt (fun r : ℝ => Real.exp (2*(d.1+r*v.1)) *
      (eval x (A i j) + r*eval x (B i j))) (eval x (u.tangent d v i j)) 0 := by
    have a := ((((hasDerivAt_id' (0:ℝ)).mul_const v.1).const_add d.1).const_mul 2).exp
    have b := ((hasDerivAt_id' (0:ℝ)).mul_const (eval x (B i j))).const_add (eval x (A i j))
    convert a.mul b using 1
    rw [Atlas.tangent,u.physical_metric,u.X_eq hd]
    simp only [A,B,Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul,zero_mul,add_zero]
    ring
  have he : Tendsto (fun r : ℝ => d + r • v) (𝓝 0) (𝓝 d) := by
    simpa only [zero_smul,add_zero] using (show Continuous
      (fun r : ℝ => d + r • v) by fun_prop).tendsto 0
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [he.eventually hd.nhds] with r hr
  rw [u.physical_metric,u.X_eq hr]
  simp only [A,B,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    map_add synthesize,map_smul synthesize,Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul,add_assoc]

def Atlas.liouville (d v : State) := avg (pair (u.W d).P (u.tangent d v))


theorem Atlas.pullback (hd : Ball s u.t d) (v : State) :
    u.liouville d v = c * dVol (u.z d) (u.tangent d v) +
      modePair d.2.2 v.2.1 + v.1 * u.scaleMomentum d := by
  have hu := synthesis_free v.2.1
  have hz : avg (pair (u.Z d) (synthesize v.2.1)) = 0 := by
    rw [pair_comm]
    exact (u.complement d).cut _ hu.sym hu.trace hu.div
  have hU : avg (pair (u.P d) (synthesize v.2.1)) =
      Real.exp (-(2*d.1)) * modePair d.2.2 v.2.1 := by
    rw [Atlas.P,u.K_eq hd,add_pair,rate_pair,map_add,map_smul,hz,add_zero,smul_eq_mul,
      modePair,(mode_sum _ _).tsum_eq]
  have hP : (u.W d).P = c • (volumeCovector (u.z d) 1).1 + u.P d := rfl
  rw [Atlas.liouville,hP,add_pair,rate_pair,map_add,map_smul,smul_eq_mul,dVol_eq,add_assoc]
  congr 1
  rw [Atlas.tangent,pair_add,pair_rate,pair_rate,map_add,map_smul,map_smul,hU,
    smul_eq_mul,smul_eq_mul,Real.exp_neg,Atlas.scaleMomentum]
  field_simp

theorem Atlas.canonical (hd : Ball s u.t d) (v : State) :
    u.liouville d v = c * dVol (u.z d) (u.tangent d v) +
      (∑' i, coefficient d.2.2 i * coefficient v.2.1 i) - (v.1/hubble c) * u.H d := by
  have k : hubble c ≠ 0 := by unfold hubble; exact div_ne_zero (neg_ne_zero.mpr u.branch) (by norm_num)
  rw [u.pullback hd,modePair,u.scale_law]
  field_simp
  ring

#print axioms Atlas.has_tangent
#print axioms Atlas.canonical
end ADM.Quantum.LatticeAtlas
