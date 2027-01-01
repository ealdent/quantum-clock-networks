import TorusComplementKernel

/-! # A zero-mean smooth Poisson solution for every smooth periodic source

Tracing the nonzero Fourier TT projector through a full matrix basis gives
its rank two at each frequency. This reuses the real tensor series with
all spatial derivatives and does not require a separate scalar Fourier
summation assumption. -/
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


def integralKernel (f : R) : R :=
  (1/2:ℝ) • ∑ a, ∑ b, inverseTT (source f a b) a b

theorem traced (p : Ray) (l : Fin 2) (r : ℝ) :
    (∑ a, ∑ b, (pol p.val l a b * r / 2) * pol p.val l a b) = r := by
  calc
    _ = pair (pol p.val l) (pol p.val l) * (r/2) := by
      simp only [pair,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = r := by rw [LatticeTT.pol_norm (forward_ne p.property)]; ring

theorem lap_moment (f : R) (p : Ray) (t : Fin 2) :
    avg (lap (integralKernel f) * sine p.val (shift t)) =
      avg (f * sine p.val (shift t)) := by
  rw [integralKernel,map_smul,smul_mul_assoc,map_smul,smul_eq_mul]
  simp only [map_sum,Finset.sum_mul,lower_moment,source_read,Fin.sum_univ_two,
    Finset.sum_add_distrib,traced]
  ring

def poisson (f : R) := integralKernel f - avg (integralKernel f) • (1:R)

theorem poisson_mean (f : R) : avg (poisson f) = 0 := by
  rw [poisson,map_sub,map_smul,avg_one,smul_eq_mul,mul_one,sub_self]

theorem lap_poisson (f : R) : lap (poisson f) = f - avg f • (1:R) := by
  rw [poisson,map_sub,map_smul,lap_one,smul_zero,sub_zero]
  apply sub_eq_zero.mp
  apply Project.scalar_modes
  · rw [mul_one,map_sub,lap_mean,map_sub,map_smul,avg_one,smul_eq_mul,mul_one,sub_self,sub_self]
  intro p t
  rw [sub_mul,sub_mul,map_sub,map_sub,lap_moment,smul_mul_assoc,one_mul,map_smul,
    mean_sine (forward_ne p.property),smul_zero,sub_zero,sub_self]

theorem lap_solve {f : R} (hf : avg f = 0) : lap (poisson f) = f := by
  rw [lap_poisson,hf,zero_smul,sub_zero]

#print axioms lap_moment
#print axioms lap_poisson
#print axioms lap_solve
end ADM.Quantum.TorusAtlas.Complementary
