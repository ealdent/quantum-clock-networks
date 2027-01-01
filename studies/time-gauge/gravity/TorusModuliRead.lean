import TorusModuliConstraints
import LatticeChartRead

/-! # Recovering all coordinates from the physical ADM data -/
noncomputable section
namespace ADM.Quantum.TorusModuli
open TorusSpace Wheeler Filter LatticeLift
open LatticeCharge (Site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeChart (scaleOf delta_trace)
variable {S : Finset Site} {s c : ℝ} (u : Chart S s c) {d : Input S}

def extract (S : Finset Site) (A : Tensor R) : Coord S := (project A,LatticeChart.extract S A)

theorem project_field (x : Coord S) : project (field x) = x.1 := by
  funext i
  rw [project,basis,field,pair_add,map_add,(uniform_probe _).field_zero,add_zero]
  exact congrFun (project_uniform x.1) i

theorem extract_field (x : Coord S) : extract S (field x) = x := by
  have h : LatticeReduced.Normal (uniform x.1) := by
    refine ⟨(uniform_probe x.1).sym,fun _ _ hp _ r => ?_⟩
    rw [pair_comm]
    simp only [pair,uniform,LatticeTT.tensor,smul_mul_assoc,one_mul,map_sum,map_smul,
      mean_sine hp,smul_zero,Finset.sum_const_zero]
  refine Prod.ext (project_field x) ?_
  change LatticeChart.extract S (field x) = x.2
  funext i b
  rw [LatticeChart.extract,field,map_add,map_add,LinearMap.add_apply,h.section,zero_add]
  exact congrFun (congrFun (LatticeChart.extract_field x.2) i) b

theorem Chart.extract_P (d : Input S) :
    extract S (u.P d) = Real.exp (-(2*d.1)) • d.2.2 := by
  refine Prod.ext (u.project_P d) ?_
  change LatticeChart.extract S (u.P d) = Real.exp (-(2*d.1)) • d.2.2.2
  funext i b
  rw [LatticeChart.extract,Chart.P,map_add,map_smul,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,(u.complement d).normal.section,add_zero]
  exact congrArg (Real.exp (-(2*d.1)) • ·)
    (congrFun (congrFun (congrArg Prod.snd (extract_field d.2.2)) i) b)

theorem Chart.scale_of (hd : Inside s u.t d) : scaleOf (u.z d) = d.1 := by
  change Real.log (eval 0 (pair delta (u.q d))/3) / 2 = d.1
  rw [u.physical_metric hd,pair_rate,pair_add,(field_trig _).trace,delta_trace,add_zero,
    map_smul,map_ofNat,smul_eq_mul,mul_div_cancel_right₀ _ (by norm_num),Real.log_exp]
  ring

/-- Decode at known branch parameter, with no reference to a chart radius
or a chosen solution of the nonlinear equations. -/
def decode (S : Finset Site) (c : ℝ) (z : Q) (π : Tensor R) : Input S :=
  (scaleOf z,
    extract S (Real.exp (-(2*scaleOf z)) • (g z).q - delta),
    Real.exp (2*scaleOf z) • extract S (π - c • (volumeCovector z 1).1))

theorem Chart.decode_data (hd : Inside s u.t d) : decode S c (u.z d) (u.W d).P = d := by
  have hp : (u.W d).P - c • (volumeCovector (u.z d) 1).1 = u.P d := add_sub_cancel_left _ _
  rw [decode,u.scale_of hd,hp,← Chart.q,u.physical_metric hd,u.extract_P,smul_smul,smul_smul,
    ← Real.exp_add,← Real.exp_add,neg_add_cancel,add_neg_cancel,Real.exp_zero,one_smul,
    one_smul,add_sub_cancel_left,extract_field]

theorem Chart.injective :
    Set.InjOn (fun d => (u.z d,(u.W d).P)) {d | Inside s u.t d} := by
  intro d hd e he h
  exact (u.decode_data hd).symm.trans
    ((congrArg (fun a : Q × Tensor R => decode S c a.1 a.2) h).trans (u.decode_data he))

#print axioms Chart.decode_data
#print axioms Chart.injective
end ADM.Quantum.TorusModuli
