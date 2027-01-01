import LatticeLiftSpace
import LatticeLiftEnergy

/-! # Unintegrated momentum source

This form uses density-valued contravariant momenta and no inverse
metric. It is linear in each of the metric and the momentum. -/
noncomputable section
namespace ADM.Quantum.LatticeLift
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000

def flux (q P : Tensor R) (a : I) : R :=
  ∑ i, ∑ j, (P i j * chart.d a (q i j) - (chart.d i (P i j*q a j) + chart.d j (P i j*q i a)))

theorem flux_left (A B P : Tensor R) (a : I) : flux (A+B) P a = flux A P a + flux B P a := by
  simp only [flux,Pi.add_apply,map_add,mul_add,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem flux_right (q A B : Tensor R) (a : I) : flux q (A+B) a = flux q A a + flux q B a := by
  simp only [flux,Pi.add_apply,add_mul,map_add,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem flux_scale_left (q P : Tensor R) (a : I) (t : ℝ) :
    flux (t • q) P a = t • flux q P a := by
  simp only [flux,Pi.smul_apply,Derivation.map_smul,mul_smul_comm,Finset.smul_sum,smul_sub,smul_add]

theorem flux_scale_right (q P : Tensor R) (a : I) (t : ℝ) :
    flux q (t • P) a = t • flux q P a := by
  simp only [flux,Pi.smul_apply,smul_mul_assoc,Derivation.map_smul,Finset.smul_sum,smul_sub,smul_add]

theorem flux_flat {P : Tensor R} (hp : Sym P) (a : I) :
    flux delta P a = -(divT chart P a + divT chart P a) := by
  have e (i j : I) : chart.d a ((delta : Tensor R) i j) = 0 := by
    by_cases h : i=j <;> simp [delta,h]
  simp only [flux,e,mul_zero,zero_sub,Finset.sum_neg_distrib,Finset.sum_add_distrib]
  congr 1
  congr 1
  · simp [delta,apply_ite,divT]
  · rw [Finset.sum_comm]
    simp [delta,apply_ite,divT,hp a]

theorem flux_poly {h P : Tensor R} (hh : Fourier h) (hp : Fourier P) (a : I) :
    Trig (flux h P a) :=
  Trig.all fun i => Trig.all fun j => ((hp i j).mul ((hh i j).d _)).sub
    ((((hp i j).mul (hh a j)).d _).add (((hp i j).mul (hh i a)).d _))

theorem flux_mean (q P : Tensor R) (a : I) :
    avg (flux q P a) = avg (pair P (dT chart a q)) := by
  simp only [flux,map_sum,map_sub,map_add,stokes,add_zero,sub_zero,pair,dT]

private theorem flux_piece (q P : Tensor R) (X : Vec R) (a i j : I) :
    avg (P i j * (X a * chart.d a (q i j) + q a j * chart.d i (X a) +
      q i a * chart.d j (X a))) =
    avg (X a * (P i j * chart.d a (q i j) -
      (chart.d i (P i j*q a j) + chart.d j (P i j*q i a)))) := by
  have e := stokes i (X a * (P i j*q a j))
  have f := stokes j (X a * (P i j*q i a))
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at e f
  rw [← sub_eq_zero,← map_sub]
  convert congrArg₂ (·+·) e f using 1
  · rw [← map_add]
    congr 1
    ring
  · rw [add_zero]

theorem flux_smeared (q P : Tensor R) (X : Vec R) :
    avg (pair P (lie chart X q)) = avg (dot X (flux q P)) := by
  simp only [pair,lie,flux,dot,Finset.mul_sum,map_sum,flux_piece]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem initial_shift (z : Q) (c : ℝ) (P : Tensor R) (hp : Sym P) (X : Vec R) :
    (g z).D (initial z c P hp) integral X = avg (dot X (flux (g z).q P)) := by
  have h := LatticeCharge.spatial_move z (pack (P,0)) X c
  simp only [LatticeCharge.spatial,tangent_X,HJ.movedMomentum,HJ.volume,HJ.momentumAt_label] at h
  change pairing (c • region.mom z metric.v + pack (P,0)) (pack (Symbol.v (g z) (phi z) X)) =
    pairing (pack (P,0)) (pack (Symbol.v (g z) (phi z) X)) at h
  rw [metric_volume_mom,← packLinear_apply,← packLinear_apply (P,0),
    ← map_smul,← map_add,packLinear_apply,packLinear_apply,pairing_pack,pairing_pack] at h
  simp only [Symbol.test,Symbol.contract,Symbol.v,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,volumeCovector,smul_zero,zero_mul,add_zero] at h
  rw [← flux_smeared]
  simp only [Metric.D,initial,zero_mul,add_zero]
  exact h

#print axioms flux_flat
#print axioms flux_smeared
#print axioms initial_shift
end ADM.Quantum.LatticeLift
