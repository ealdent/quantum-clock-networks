import TorusMetricRates
import TorusAtlasProject
import TorusLapseUnique

/-! # The smooth torus Laplacian and its harmonic kernel -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Complementary
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (Lattice TT freqSq freq tensor pol)
open LatticeAtlas (atomTT atom_pack atom_free SmoothLimit)
open Contact (partials)

open Project (Rapid readout readout_rapid total total_free synth_wave)
open TensorForm (K K_pos K_ge_one Ray Forward forward_ne shift)
open LatticeGauge (parts strain strain_entry)
open TorusLapse (flatGauge metricRate Cap)
open TorusMetric (drift bend)
variable {s c : ℝ} {d : State} {u : Atlas s c}

open LatticeTT (d_sine d_cosine freq_sq freqSq_pos)
variable {f g : R}

def lap : Module.End ℝ R where
  toFun f := ∑ j, chart.d j (chart.d j f)
  map_add' a b := by simp only [map_add,Finset.sum_add_distrib]
  map_smul' r a := by simp only [Derivation.map_smul,← Finset.smul_sum,RingHom.id_apply]

theorem lap_apply (a : R) : lap a = ∑ j, chart.d j (chart.d j a) := rfl

theorem lap_mean (a : R) : avg (lap a) = 0 := by
  simp only [lap_apply,map_sum,stokes,Finset.sum_const_zero]

theorem lap_one : lap 1 = 0 := by
  simp only [lap_apply,Derivation.map_one_eq_zero,map_zero,Finset.sum_const_zero]

theorem lap_d (j : I) (a : R) : lap (chart.d j a) = chart.d j (lap a) := by
  rw [lap_apply,lap_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [chart.commute j i,chart.commute j i]

theorem lap_sine (p : Lattice) (r : ℝ) :
    lap (sine p r) = -(freqSq p) • sine p r := by
  simp only [lap_apply,d_sine,Derivation.map_smul,d_cosine,smul_smul,← Finset.sum_smul]
  rw [freqSq,← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

theorem lap_test (a : R) (p : Lattice) (r : ℝ) :
    avg (lap a * sine p r) = -(freqSq p) * avg (a * sine p r) := by
  have e (g : R) : avg (a * lap g) = avg (lap a * g) := by
    simp only [lap_apply,Finset.sum_mul,Finset.mul_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [parts,parts,neg_neg]
  rw [← e,lap_sine,mul_smul_comm,map_smul,smul_eq_mul]

theorem lap_kernel (hm : avg f = 0) (h : lap f = 0) : f = 0 := by
  apply Project.scalar_modes (by rw [mul_one,hm])
  intro p b
  have a := lap_test f p.val (shift b)
  rw [h,zero_mul,map_zero,eq_comm] at a
  exact (mul_eq_zero.mp a).resolve_left (neg_ne_zero.mpr (freqSq_pos (forward_ne p.property)).ne')

theorem lap_unique (hm : avg f = avg g) (h : lap f = lap g) : f = g :=
  sub_eq_zero.mp (lap_kernel (by rw [map_sub,hm,sub_self]) (by rw [map_sub,h,sub_self]))

#print axioms lap_unique
end ADM.Quantum.TorusAtlas.Complementary
