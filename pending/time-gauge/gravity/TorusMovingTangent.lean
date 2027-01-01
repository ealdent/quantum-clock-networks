import TorusMovingExpand

/-! # The first momentum variation uses only the free increment -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Gauge Ball Coord frame)
open TorusLapse (Cap)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a ε η δ C K : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {X P B F : Tensor R} {f : R}

theorem test_momentum (b : Gauge u) (hd : Ball s u.t d) (hz : Ball s u.t z) (hr : d.1 = z.1) :
    avg (pair (momentum u d z) (testP b z)) =
      avg (pair (exp (-(2*z.1)) • free d z) (testP b z)) := by
  have hf := b.isFree hz
  have hh := (complement hd hz hr).cut (b.speed z) hf.sym hf.trace hf.div
  rw [pair_sub,map_sub] at hh
  rw [pair_comm,testP_eq,LatticeLift.rate_pair,map_smul,smul_eq_mul,
    sub_eq_zero.mp hh,pair_comm (exp _ • _),LatticeLift.rate_pair,map_smul,smul_eq_mul]

def tangent (b : Gauge u) (z e : Input) :=
  avg (pair (exp (-(2*z.1)) • frame e.2.2) (testP b z)) +
  avg (linearQ b z (frame e.2.1)) -
  fderiv ℝ (fun y => Curv.A b y z) z e

theorem lie_smul (r : ℝ) (Y : Vec R) (X : Tensor R) :
    lie chart Y (r • X) = r • lie chart Y X := by
  funext i j
  simp only [lie,Pi.smul_apply,Derivation.map_smul,smul_mul_assoc,mul_smul_comm,
    smul_add,Finset.smul_sum]

theorem linearQ_smul (b : Gauge u) (z : Input) (r : ℝ) (X : Tensor R) :
    linearQ b z (r • X) = r • linearQ b z X := by
  simp only [linearQ,lie_smul,LatticeLift.pair_rate,LatticeLift.rate_pair,
    mul_smul_comm,smul_add,smul_sub]

theorem tangent_smul (b : Gauge u) (z e : Input) (r : ℝ) :
    tangent b z (r • e) = r * tangent b z e := by
  simp only [tangent,Prod.smul_snd,Prod.smul_fst,map_smul,linearQ_smul,
    smul_comm (exp (-(2*z.1))) r,LatticeLift.rate_pair,smul_eq_mul,mul_add,mul_sub]

#print axioms test_momentum
#print axioms lie_smul
#print axioms linearQ_smul
#print axioms tangent_smul

end ADM.Quantum.Motion.Moving
